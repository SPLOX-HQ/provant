package gateway

import (
	"context"
	"encoding/json"
)

// SpendRaw is the spend report's merged `reported` value as the core printed it, its chunk count
// and its report_merge calls (for TestReportChunks).
func (s *Server) SpendRaw(ctx context.Context, from, to int64, by string, group any) (json.RawMessage, int, int, error) {
	r, err := s.spend(ctx, from, to, by, group, reportChunk())
	if err != nil {
		return nil, 0, 0, err
	}
	return r.Raw, r.Chunks, r.Merges, nil
}

// SpendChunk is the spend report in chunks of chunk rows, with no cap (0: one core call over every
// row), for TestReportScale.
func (s *Server) SpendChunk(ctx context.Context, from, to int64, by string, group any, chunk int) (json.RawMessage, int, int, error) {
	if chunk <= 0 {
		chunk = 1 << 40
	}
	r, err := s.spend(ctx, from, to, by, group, chunk)
	if err != nil {
		return nil, 0, 0, err
	}
	return r.Raw, r.Chunks, r.Merges, nil
}

// ReportMergeFanIn is reportMergeFanIn.
const ReportMergeFanIn = reportMergeFanIn
