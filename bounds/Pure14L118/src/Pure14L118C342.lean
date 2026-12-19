import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30352 : Forces 14 118 11 [1,3,0,0,0,9,0,7,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30353 : Forces 14 118 11 [1,3,10,0,0,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step56073 : Forces 14 118 12 [1,3,0,10,0,9,0,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step56074 : Forces 14 118 12 [1,3,11,10,0,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step56075 : Forces 14 118 12 [1,3,0,10,11,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step138215 : Forces 14 118 14 [1,3,0,10,0,9,11,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step138216 : Forces 14 118 14 [1,3,13,10,0,9,11,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step138217 : Forces 14 118 14 [1,3,0,10,13,9,11,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step138218 : Forces 14 118 14 [1,3,0,10,0,9,11,7,5,13,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step164044 : Forces 14 118 15 [1,3,0,10,0,9,11,7,5,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164045 : Forces 14 118 15 [1,3,14,10,0,9,11,7,5,0,13,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step164046 : Forces 14 118 15 [1,3,0,10,14,9,11,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step164047 : Forces 14 118 15 [1,3,0,10,0,9,11,7,5,14,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step138219 : Forces 14 118 14 [1,3,0,10,0,9,11,7,5,0,13,6,2] [] Required := by
  refine splitGap ?_ step164044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164045⟩, True.intro⟩, step164046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96460 : Forces 14 118 13 [1,3,0,10,0,9,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138216⟩, True.intro⟩, step138217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138218⟩, step138219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56076 : Forces 14 118 12 [1,3,0,10,0,9,11,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96460
  decide +kernel

theorem step56077 : Forces 14 118 12 [1,3,0,10,0,9,0,7,5,11,0,6,2] [] Required := by
  refine priced 10002 [(573,p 0x366ad435691ab41528e626394834618830c2),(104,p 0x1b356a18b49524e61e314824418820c2),(208,p 0x1b356a16b49324e61a314824418820c2),(209,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step138220 : Forces 14 118 14 [1,3,0,10,0,9,0,7,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step138221 : Forces 14 118 14 [1,3,13,10,0,9,0,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step164048 : Forces 14 118 15 [1,3,0,10,13,9,0,7,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164049 : Forces 14 118 15 [1,3,14,10,13,9,0,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step164050 : Forces 14 118 15 [1,3,0,10,13,9,14,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step164051 : Forces 14 118 15 [1,3,0,10,13,9,0,7,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138222 : Forces 14 118 14 [1,3,0,10,13,9,0,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step164048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164050⟩, True.intro⟩, True.intro⟩, step164051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164052 : Forces 14 118 15 [1,3,0,10,0,9,13,7,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164053 : Forces 14 118 15 [1,3,14,10,0,9,13,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174987 : Forces 14 118 16 [1,3,0,10,14,9,13,7,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174988 : Forces 14 118 16 [1,3,15,10,14,9,13,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174989 : Forces 14 118 16 [1,3,0,10,14,9,13,7,5,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step164054 : Forces 14 118 15 [1,3,0,10,14,9,13,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164055 : Forces 14 118 15 [1,3,0,10,0,9,13,7,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138223 : Forces 14 118 14 [1,3,0,10,0,9,13,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step164052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164053⟩, True.intro⟩, step164054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138224 : Forces 14 118 14 [1,3,0,10,0,9,0,7,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step96461 : Forces 14 118 13 [1,3,0,10,0,9,0,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step138220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138221⟩, True.intro⟩, step138222⟩, True.intro⟩, step138223⟩, True.intro⟩, True.intro⟩, step138224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56078 : Forces 14 118 12 [1,3,0,10,0,9,0,7,5,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step96461
  decide +kernel

theorem step30354 : Forces 14 118 11 [1,3,0,10,0,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56074⟩, True.intro⟩, step56075⟩, True.intro⟩, step56076⟩, True.intro⟩, True.intro⟩, step56077⟩, step56078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56079 : Forces 14 118 12 [1,3,0,0,10,9,0,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step56080 : Forces 14 118 12 [1,3,11,0,10,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step56081 : Forces 14 118 12 [1,3,0,11,10,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step56082 : Forces 14 118 12 [1,3,0,0,10,9,11,7,5,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step56083 : Forces 14 118 12 [1,3,0,0,10,9,0,7,5,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56084 : Forces 14 118 12 [1,3,0,0,10,9,0,7,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30355 : Forces 14 118 11 [1,3,0,0,10,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56080⟩, step56081⟩, True.intro⟩, True.intro⟩, step56082⟩, True.intro⟩, True.intro⟩, step56083⟩, step56084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56085 : Forces 14 118 12 [1,3,0,0,0,9,10,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step56086 : Forces 14 118 12 [1,3,11,0,0,9,10,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step138225 : Forces 14 118 14 [1,3,0,11,0,9,10,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step138226 : Forces 14 118 14 [1,3,13,11,0,9,10,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138227 : Forces 14 118 14 [1,3,0,11,13,9,10,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step138228 : Forces 14 118 14 [1,3,0,11,0,9,10,7,5,13,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a46ad02d6726414834618830c2),(1,p 0xd9ab50d5a46ad02d6726414834518828c2),(1,p 0x6cd5a86ad2356826414834518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step138229 : Forces 14 118 14 [1,3,0,11,0,9,10,7,5,0,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step96462 : Forces 14 118 13 [1,3,0,11,0,9,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138226⟩, True.intro⟩, step138227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138228⟩, step138229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56087 : Forces 14 118 12 [1,3,0,11,0,9,10,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96462
  decide +kernel

theorem step56088 : Forces 14 118 12 [1,3,0,0,11,9,10,7,5,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step56089 : Forces 14 118 12 [1,3,0,0,0,9,10,7,5,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step56090 : Forces 14 118 12 [1,3,0,0,0,9,10,7,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30356 : Forces 14 118 11 [1,3,0,0,0,9,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56086⟩, step56087⟩, step56088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56089⟩, step56090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30357 : Forces 14 118 11 [1,3,0,0,0,9,0,7,5,10,0,6,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step56091 : Forces 14 118 12 [1,3,0,0,0,9,0,7,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step56092 : Forces 14 118 12 [1,3,11,0,0,9,0,7,5,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52921ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step138230 : Forces 14 118 14 [1,3,0,11,0,9,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step138231 : Forces 14 118 14 [1,3,13,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step164056 : Forces 14 118 15 [1,3,0,11,13,9,0,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164057 : Forces 14 118 15 [1,3,14,11,13,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174990 : Forces 14 118 16 [1,3,0,11,13,9,14,7,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174991 : Forces 14 118 16 [1,3,15,11,13,9,14,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174992 : Forces 14 118 16 [1,3,0,11,13,9,14,7,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step164058 : Forces 14 118 15 [1,3,0,11,13,9,14,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164059 : Forces 14 118 15 [1,3,0,11,13,9,0,7,5,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step138232 : Forces 14 118 14 [1,3,0,11,13,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164058⟩, True.intro⟩, True.intro⟩, step164059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164060 : Forces 14 118 15 [1,3,0,11,0,9,13,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164061 : Forces 14 118 15 [1,3,14,11,0,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step164062 : Forces 14 118 15 [1,3,0,11,14,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step164063 : Forces 14 118 15 [1,3,0,11,0,9,13,7,5,14,10,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step138233 : Forces 14 118 14 [1,3,0,11,0,9,13,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164061⟩, True.intro⟩, step164062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138234 : Forces 14 118 14 [1,3,0,11,0,9,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96463 : Forces 14 118 13 [1,3,0,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138231⟩, True.intro⟩, step138232⟩, True.intro⟩, step138233⟩, True.intro⟩, True.intro⟩, step138234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56093 : Forces 14 118 12 [1,3,0,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step96463
  decide +kernel

theorem step138235 : Forces 14 118 14 [1,3,0,0,11,9,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step138236 : Forces 14 118 14 [1,3,13,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step164064 : Forces 14 118 15 [1,3,0,13,11,9,0,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164065 : Forces 14 118 15 [1,3,14,13,11,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174993 : Forces 14 118 16 [1,3,0,13,11,9,14,7,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174994 : Forces 14 118 16 [1,3,15,13,11,9,14,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174995 : Forces 14 118 16 [1,3,0,13,11,9,14,7,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step164066 : Forces 14 118 15 [1,3,0,13,11,9,14,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164067 : Forces 14 118 15 [1,3,0,13,11,9,0,7,5,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step138237 : Forces 14 118 14 [1,3,0,13,11,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164066⟩, True.intro⟩, True.intro⟩, step164067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138238 : Forces 14 118 14 [1,3,0,0,11,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step138239 : Forces 14 118 14 [1,3,0,0,11,9,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96464 : Forces 14 118 13 [1,3,0,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138236⟩, step138237⟩, True.intro⟩, True.intro⟩, step138238⟩, True.intro⟩, True.intro⟩, step138239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56094 : Forces 14 118 12 [1,3,0,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step96464
  decide +kernel

theorem step56095 : Forces 14 118 12 [1,3,0,0,0,9,11,7,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step56096 : Forces 14 118 12 [1,3,0,0,0,9,0,7,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30358 : Forces 14 118 11 [1,3,0,0,0,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step56091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56092⟩, step56093⟩, step56094⟩, True.intro⟩, step56095⟩, True.intro⟩, True.intro⟩, step56096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16419 : Forces 14 118 10 [1,3,0,0,0,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30353⟩, step30354⟩, step30355⟩, True.intro⟩, step30356⟩, True.intro⟩, True.intro⟩, step30357⟩, step30358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30359 : Forces 14 118 11 [1,3,0,0,0,0,9,7,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step30360 : Forces 14 118 11 [1,3,10,0,0,0,9,7,5,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1b5ca52479a58841842082102),(666,p 0x1b5ca52479658841842082102),(667,p 0x1b54a5247962108),(2000,p 0x1754a5247962108),(667,p 0x5ca5287962108)] ?_
  decide +kernel

theorem step56097 : Forces 14 118 12 [1,3,0,10,0,0,9,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step56098 : Forces 14 118 12 [1,3,11,10,0,0,9,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step56099 : Forces 14 118 12 [1,3,0,10,11,0,9,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step138240 : Forces 14 118 14 [1,3,0,10,0,11,9,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step138241 : Forces 14 118 14 [1,3,13,10,0,11,9,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138242 : Forces 14 118 14 [1,3,0,10,13,11,9,7,5,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40b51c528c34618830c2),(833,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step138243 : Forces 14 118 14 [1,3,0,10,0,11,9,7,5,13,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a46ad02d6726414834618830c2),(1,p 0xd9ab50d5a46ad02d6726414834518828c2),(1,p 0x6cd5a86ad2356826414834518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step138244 : Forces 14 118 14 [1,3,0,10,0,11,9,7,5,0,13,6,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step96465 : Forces 14 118 13 [1,3,0,10,0,11,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138241⟩, True.intro⟩, step138242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138243⟩, step138244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56100 : Forces 14 118 12 [1,3,0,10,0,11,9,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96465
  decide +kernel

theorem step56101 : Forces 14 118 12 [1,3,0,10,0,0,9,7,5,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step138245 : Forces 14 118 14 [1,3,0,10,0,0,9,7,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step138246 : Forces 14 118 14 [1,3,13,10,0,0,9,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step164068 : Forces 14 118 15 [1,3,0,10,13,0,9,7,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164069 : Forces 14 118 15 [1,3,14,10,13,0,9,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step164070 : Forces 14 118 15 [1,3,0,10,13,14,9,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step164071 : Forces 14 118 15 [1,3,0,10,13,0,9,7,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138247 : Forces 14 118 14 [1,3,0,10,13,0,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step164068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164069⟩, True.intro⟩, True.intro⟩, step164070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164072 : Forces 14 118 15 [1,3,0,10,0,13,9,7,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164073 : Forces 14 118 15 [1,3,14,10,0,13,9,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174996 : Forces 14 118 16 [1,3,0,10,14,13,9,7,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174997 : Forces 14 118 16 [1,3,15,10,14,13,9,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174998 : Forces 14 118 16 [1,3,0,10,14,13,9,7,5,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step164074 : Forces 14 118 15 [1,3,0,10,14,13,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164075 : Forces 14 118 15 [1,3,0,10,0,13,9,7,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138248 : Forces 14 118 14 [1,3,0,10,0,13,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step164072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164073⟩, True.intro⟩, step164074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138249 : Forces 14 118 14 [1,3,0,10,0,0,9,7,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step96466 : Forces 14 118 13 [1,3,0,10,0,0,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step138245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138246⟩, True.intro⟩, step138247⟩, step138248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56102 : Forces 14 118 12 [1,3,0,10,0,0,9,7,5,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step96466
  decide +kernel

theorem step30361 : Forces 14 118 11 [1,3,0,10,0,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56098⟩, True.intro⟩, step56099⟩, step56100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56101⟩, step56102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56103 : Forces 14 118 12 [1,3,0,0,10,0,9,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step56104 : Forces 14 118 12 [1,3,11,0,10,0,9,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step56105 : Forces 14 118 12 [1,3,0,11,10,0,9,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step56106 : Forces 14 118 12 [1,3,0,0,10,11,9,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step56107 : Forces 14 118 12 [1,3,0,0,10,0,9,7,5,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56108 : Forces 14 118 12 [1,3,0,0,10,0,9,7,5,0,11,6,2] [] Required := by
  refine priced 4998 [(222,p 0x1b35491aa40b51c992628f2c518828c2),(889,p 0x54a52478c628b1c318818c2),(111,p 0x294a0c630b1c318818c2),(778,p 0x2108)] ?_
  decide +kernel

theorem step30362 : Forces 14 118 11 [1,3,0,0,10,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56104⟩, step56105⟩, True.intro⟩, step56106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56107⟩, step56108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56109 : Forces 14 118 12 [1,3,0,0,0,10,9,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step56110 : Forces 14 118 12 [1,3,11,0,0,10,9,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step138250 : Forces 14 118 14 [1,3,0,11,0,10,9,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step138251 : Forces 14 118 14 [1,3,13,11,0,10,9,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138252 : Forces 14 118 14 [1,3,0,11,13,10,9,7,5,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40b51c528c34618830c2),(833,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step138253 : Forces 14 118 14 [1,3,0,11,0,10,9,7,5,13,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a46ad02d6726414834618830c2),(1,p 0xd9ab50d5a46ad02d6726414834518828c2),(1,p 0x6cd5a86ad2356826414834518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step138254 : Forces 14 118 14 [1,3,0,11,0,10,9,7,5,0,13,6,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step96467 : Forces 14 118 13 [1,3,0,11,0,10,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138251⟩, True.intro⟩, step138252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138253⟩, step138254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56111 : Forces 14 118 12 [1,3,0,11,0,10,9,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96467
  decide +kernel

theorem step56112 : Forces 14 118 12 [1,3,0,0,11,10,9,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step56113 : Forces 14 118 12 [1,3,0,0,0,10,9,7,5,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56114 : Forces 14 118 12 [1,3,0,0,0,10,9,7,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30363 : Forces 14 118 11 [1,3,0,0,0,10,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56110⟩, step56111⟩, step56112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56113⟩, step56114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30364 : Forces 14 118 11 [1,3,0,0,0,0,9,7,5,10,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step30365 : Forces 14 118 11 [1,3,0,0,0,0,9,7,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step16420 : Forces 14 118 10 [1,3,0,0,0,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30360⟩, step30361⟩, step30362⟩, step30363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30364⟩, step30365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16421 : Forces 14 118 10 [1,3,0,0,0,0,0,7,5,9,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9ab50d5a46ad05d54cf34618830c2),(1,p 0xd9ab50d5a46ad055544d34518828c2),(1,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step30366 : Forces 14 118 11 [1,3,0,0,0,0,0,7,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step30367 : Forces 14 118 11 [1,3,10,0,0,0,0,7,5,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step56115 : Forces 14 118 12 [1,3,0,10,0,0,0,7,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step56116 : Forces 14 118 12 [1,3,11,10,0,0,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step138255 : Forces 14 118 14 [1,3,0,10,11,0,0,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step138256 : Forces 14 118 14 [1,3,13,10,11,0,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step164076 : Forces 14 118 15 [1,3,0,10,11,13,0,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164077 : Forces 14 118 15 [1,3,14,10,11,13,0,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164078 : Forces 14 118 15 [1,3,0,10,11,13,14,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step164079 : Forces 14 118 15 [1,3,0,10,11,13,0,7,5,14,9,6,2] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step138257 : Forces 14 118 14 [1,3,0,10,11,13,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164078⟩, True.intro⟩, True.intro⟩, step164079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164080 : Forces 14 118 15 [1,3,0,10,11,0,13,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164081 : Forces 14 118 15 [1,3,14,10,11,0,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164082 : Forces 14 118 15 [1,3,0,10,11,14,13,7,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step164083 : Forces 14 118 15 [1,3,0,10,11,0,13,7,5,14,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step138258 : Forces 14 118 14 [1,3,0,10,11,0,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164081⟩, True.intro⟩, True.intro⟩, step164082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138259 : Forces 14 118 14 [1,3,0,10,11,0,0,7,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step96468 : Forces 14 118 13 [1,3,0,10,11,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138256⟩, True.intro⟩, True.intro⟩, step138257⟩, step138258⟩, True.intro⟩, True.intro⟩, step138259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56117 : Forces 14 118 12 [1,3,0,10,11,0,0,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96468
  decide +kernel

theorem step138260 : Forces 14 118 14 [1,3,0,10,0,11,0,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step138261 : Forces 14 118 14 [1,3,13,10,0,11,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step164084 : Forces 14 118 15 [1,3,0,10,13,11,0,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164085 : Forces 14 118 15 [1,3,14,10,13,11,0,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181570 : Forces 14 118 17 [1,3,0,10,13,11,14,7,5,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181571 : Forces 14 118 17 [1,3,16,10,13,11,14,7,5,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step181572 : Forces 14 118 17 [1,3,0,10,13,11,14,7,5,16,9,6,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step174999 : Forces 14 118 16 [1,3,0,10,13,11,14,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step181570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164086 : Forces 14 118 15 [1,3,0,10,13,11,14,7,5,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174999
  decide +kernel

theorem step164087 : Forces 14 118 15 [1,3,0,10,13,11,0,7,5,14,9,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step138262 : Forces 14 118 14 [1,3,0,10,13,11,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164086⟩, True.intro⟩, True.intro⟩, step164087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164088 : Forces 14 118 15 [1,3,0,10,0,11,13,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164089 : Forces 14 118 15 [1,3,14,10,0,11,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164090 : Forces 14 118 15 [1,3,0,10,14,11,13,7,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step164091 : Forces 14 118 15 [1,3,0,10,0,11,13,7,5,14,9,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step138263 : Forces 14 118 14 [1,3,0,10,0,11,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164089⟩, True.intro⟩, step164090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138264 : Forces 14 118 14 [1,3,0,10,0,11,0,7,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step96469 : Forces 14 118 13 [1,3,0,10,0,11,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138261⟩, True.intro⟩, step138262⟩, True.intro⟩, step138263⟩, True.intro⟩, True.intro⟩, step138264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56118 : Forces 14 118 12 [1,3,0,10,0,11,0,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96469
  decide +kernel

theorem step138265 : Forces 14 118 14 [1,3,0,10,0,0,11,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step138266 : Forces 14 118 14 [1,3,13,10,0,0,11,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138267 : Forces 14 118 14 [1,3,0,10,13,0,11,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step164092 : Forces 14 118 15 [1,3,0,10,0,13,11,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164093 : Forces 14 118 15 [1,3,14,10,0,13,11,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164094 : Forces 14 118 15 [1,3,0,10,14,13,11,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step164095 : Forces 14 118 15 [1,3,0,10,0,13,11,7,5,14,9,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step138268 : Forces 14 118 14 [1,3,0,10,0,13,11,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164093⟩, True.intro⟩, step164094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138269 : Forces 14 118 14 [1,3,0,10,0,0,11,7,5,13,9,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step96470 : Forces 14 118 13 [1,3,0,10,0,0,11,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138266⟩, True.intro⟩, step138267⟩, step138268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56119 : Forces 14 118 12 [1,3,0,10,0,0,11,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96470
  decide +kernel

theorem step56120 : Forces 14 118 12 [1,3,0,10,0,0,0,7,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step30368 : Forces 14 118 11 [1,3,0,10,0,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step56115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56116⟩, True.intro⟩, step56117⟩, step56118⟩, step56119⟩, True.intro⟩, True.intro⟩, step56120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56121 : Forces 14 118 12 [1,3,0,0,10,0,0,7,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step56122 : Forces 14 118 12 [1,3,11,0,10,0,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step138270 : Forces 14 118 14 [1,3,0,11,10,0,0,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step138271 : Forces 14 118 14 [1,3,13,11,10,0,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step164096 : Forces 14 118 15 [1,3,0,11,10,13,0,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164097 : Forces 14 118 15 [1,3,14,11,10,13,0,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164098 : Forces 14 118 15 [1,3,0,11,10,13,14,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step164099 : Forces 14 118 15 [1,3,0,11,10,13,0,7,5,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step138272 : Forces 14 118 14 [1,3,0,11,10,13,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164098⟩, True.intro⟩, True.intro⟩, step164099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164100 : Forces 14 118 15 [1,3,0,11,10,0,13,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164101 : Forces 14 118 15 [1,3,14,11,10,0,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181573 : Forces 14 118 17 [1,3,0,11,10,14,13,7,5,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181574 : Forces 14 118 17 [1,3,16,11,10,14,13,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181575 : Forces 14 118 17 [1,3,0,11,10,14,13,7,5,16,9,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step175000 : Forces 14 118 16 [1,3,0,11,10,14,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step181573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164102 : Forces 14 118 15 [1,3,0,11,10,14,13,7,5,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step175000
  decide +kernel

theorem step164103 : Forces 14 118 15 [1,3,0,11,10,0,13,7,5,14,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step138273 : Forces 14 118 14 [1,3,0,11,10,0,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164101⟩, True.intro⟩, True.intro⟩, step164102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138274 : Forces 14 118 14 [1,3,0,11,10,0,0,7,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step96471 : Forces 14 118 13 [1,3,0,11,10,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138271⟩, True.intro⟩, True.intro⟩, step138272⟩, step138273⟩, True.intro⟩, True.intro⟩, step138274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56123 : Forces 14 118 12 [1,3,0,11,10,0,0,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96471
  decide +kernel

theorem step138275 : Forces 14 118 14 [1,3,0,0,10,11,0,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step138276 : Forces 14 118 14 [1,3,13,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step164104 : Forces 14 118 15 [1,3,0,13,10,11,0,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164105 : Forces 14 118 15 [1,3,14,13,10,11,0,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164106 : Forces 14 118 15 [1,3,0,13,10,11,14,7,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step164107 : Forces 14 118 15 [1,3,0,13,10,11,0,7,5,14,9,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step138277 : Forces 14 118 14 [1,3,0,13,10,11,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164106⟩, True.intro⟩, True.intro⟩, step164107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164108 : Forces 14 118 15 [1,3,0,0,10,11,13,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164109 : Forces 14 118 15 [1,3,14,0,10,11,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164110 : Forces 14 118 15 [1,3,0,14,10,11,13,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step164111 : Forces 14 118 15 [1,3,0,0,10,11,13,7,5,14,9,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step138278 : Forces 14 118 14 [1,3,0,0,10,11,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164109⟩, step164110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138279 : Forces 14 118 14 [1,3,0,0,10,11,0,7,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step96472 : Forces 14 118 13 [1,3,0,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138276⟩, step138277⟩, True.intro⟩, True.intro⟩, step138278⟩, True.intro⟩, True.intro⟩, step138279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56124 : Forces 14 118 12 [1,3,0,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96472
  decide +kernel

theorem step56125 : Forces 14 118 12 [1,3,0,0,10,0,11,7,5,0,9,6,2] [] Required := by
  refine priced 4998 [(222,p 0x1b35491aa40b51c992628f2c518828c2),(889,p 0x54a52478c628b1c318818c2),(111,p 0x294a0c630b1c318818c2),(778,p 0x2108)] ?_
  decide +kernel

theorem step56126 : Forces 14 118 12 [1,3,0,0,10,0,0,7,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step30369 : Forces 14 118 11 [1,3,0,0,10,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step56121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56122⟩, step56123⟩, True.intro⟩, step56124⟩, step56125⟩, True.intro⟩, True.intro⟩, step56126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56127 : Forces 14 118 12 [1,3,0,0,0,10,0,7,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step56128 : Forces 14 118 12 [1,3,11,0,0,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step138280 : Forces 14 118 14 [1,3,0,11,0,10,0,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step138281 : Forces 14 118 14 [1,3,13,11,0,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step164112 : Forces 14 118 15 [1,3,0,11,13,10,0,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164113 : Forces 14 118 15 [1,3,14,11,13,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164114 : Forces 14 118 15 [1,3,0,11,13,10,14,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step164115 : Forces 14 118 15 [1,3,0,11,13,10,0,7,5,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step138282 : Forces 14 118 14 [1,3,0,11,13,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164114⟩, True.intro⟩, True.intro⟩, step164115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164116 : Forces 14 118 15 [1,3,0,11,0,10,13,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164117 : Forces 14 118 15 [1,3,14,11,0,10,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164118 : Forces 14 118 15 [1,3,0,11,14,10,13,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step164119 : Forces 14 118 15 [1,3,0,11,0,10,13,7,5,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step138283 : Forces 14 118 14 [1,3,0,11,0,10,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164117⟩, True.intro⟩, step164118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138284 : Forces 14 118 14 [1,3,0,11,0,10,0,7,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step96473 : Forces 14 118 13 [1,3,0,11,0,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138281⟩, True.intro⟩, step138282⟩, True.intro⟩, step138283⟩, True.intro⟩, True.intro⟩, step138284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56129 : Forces 14 118 12 [1,3,0,11,0,10,0,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96473
  decide +kernel

theorem step138285 : Forces 14 118 14 [1,3,0,0,11,10,0,7,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step138286 : Forces 14 118 14 [1,3,13,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step164120 : Forces 14 118 15 [1,3,0,13,11,10,0,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164121 : Forces 14 118 15 [1,3,14,13,11,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164122 : Forces 14 118 15 [1,3,0,13,11,10,14,7,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step164123 : Forces 14 118 15 [1,3,0,13,11,10,0,7,5,14,9,6,2] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step138287 : Forces 14 118 14 [1,3,0,13,11,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164122⟩, True.intro⟩, True.intro⟩, step164123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164124 : Forces 14 118 15 [1,3,0,0,11,10,13,7,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164125 : Forces 14 118 15 [1,3,14,0,11,10,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step164126 : Forces 14 118 15 [1,3,0,14,11,10,13,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step164127 : Forces 14 118 15 [1,3,0,0,11,10,13,7,5,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step138288 : Forces 14 118 14 [1,3,0,0,11,10,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164125⟩, step164126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138289 : Forces 14 118 14 [1,3,0,0,11,10,0,7,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step96474 : Forces 14 118 13 [1,3,0,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138286⟩, step138287⟩, True.intro⟩, True.intro⟩, step138288⟩, True.intro⟩, True.intro⟩, step138289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56130 : Forces 14 118 12 [1,3,0,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step96474
  decide +kernel

theorem step56131 : Forces 14 118 12 [1,3,0,0,0,10,11,7,5,0,9,6,2] [] Required := by
  refine priced 9999 [(370,p 0x1b35491aa40b51c528c4cf2c518828c2),(2223,p 0x2a52923491c318818c2),(1481,p 0x162108),(2593,p 0x2108)] ?_
  decide +kernel

theorem step56132 : Forces 14 118 12 [1,3,0,0,0,10,0,7,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30370 : Forces 14 118 11 [1,3,0,0,0,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step56127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56128⟩, step56129⟩, step56130⟩, True.intro⟩, step56131⟩, True.intro⟩, True.intro⟩, step56132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30371 : Forces 14 118 11 [1,3,0,0,0,0,10,7,5,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step30372 : Forces 14 118 11 [1,3,0,0,0,0,0,7,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16422 : Forces 14 118 10 [1,3,0,0,0,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step30366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30367⟩, step30368⟩, step30369⟩, step30370⟩, step30371⟩, True.intro⟩, True.intro⟩, step30372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3352 : Forces 14 118 8 [1,3,0,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 9997 [(204,p 0x1b356a1ab49b5554cf34618830c2),(204,p 0x1b356a1ab49755544f34518828c2),(408,p 0x1b356a1ab4955533cd2c518828c2),(204,p 0x1b356a1ab4955533cd2c418820c2),(409,p 0xf34529418c6)] ?_
  decide +kernel

end Pure14L118
