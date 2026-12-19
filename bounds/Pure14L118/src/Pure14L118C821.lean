import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38562 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step38563 : Forces 14 118 11 [1,6,10,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a9294111ce61a58841842082102),(1904,p 0x2a99294111ce61a2108),(953,p 0x1525291a2108)] ?_
  decide +kernel

theorem step73215 : Forces 14 118 12 [1,6,0,10,0,4,0,8,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73216 : Forces 14 118 12 [1,6,11,10,0,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step73217 : Forces 14 118 12 [1,6,0,10,11,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step73218 : Forces 14 118 12 [1,6,0,10,0,4,11,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step154280 : Forces 14 118 14 [1,6,0,10,0,4,0,8,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154281 : Forces 14 118 14 [1,6,13,10,0,4,0,8,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step179021 : Forces 14 118 16 [1,6,0,10,13,4,0,8,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184031 : Forces 14 118 17 [1,6,15,10,13,4,0,8,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186634 : Forces 14 118 19 [1,6,15,10,13,4,16,8,11,0,9,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186635 : Forces 14 118 19 [1,6,15,10,13,4,16,8,11,18,9,3,2] [] Required := by
  refine collision 0 4 9 13 32 ?_
  decide +kernel

theorem step186035 : Forces 14 118 18 [1,6,15,10,13,4,16,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step186634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184032 : Forces 14 118 17 [1,6,15,10,13,4,16,8,11,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step186035
  decide +kernel

theorem step184033 : Forces 14 118 17 [1,6,15,10,13,4,0,8,11,16,9,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step179022 : Forces 14 118 16 [1,6,15,10,13,4,0,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step184031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184032⟩, True.intro⟩, True.intro⟩, step184033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179023 : Forces 14 118 16 [1,6,0,10,13,4,15,8,11,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179024 : Forces 14 118 16 [1,6,0,10,13,4,0,8,11,15,9,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step170422 : Forces 14 118 15 [1,6,0,10,13,4,0,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step179021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179023⟩, True.intro⟩, True.intro⟩, step179024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154282 : Forces 14 118 14 [1,6,0,10,13,4,0,8,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170422
  decide +kernel

theorem step179025 : Forces 14 118 16 [1,6,0,10,0,4,13,8,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179026 : Forces 14 118 16 [1,6,15,10,0,4,13,8,11,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step179027 : Forces 14 118 16 [1,6,0,10,15,4,13,8,11,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179028 : Forces 14 118 16 [1,6,0,10,0,4,13,8,11,15,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step170423 : Forces 14 118 15 [1,6,0,10,0,4,13,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step179025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179026⟩, True.intro⟩, step179027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154283 : Forces 14 118 14 [1,6,0,10,0,4,13,8,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170423
  decide +kernel

theorem step154284 : Forces 14 118 14 [1,6,0,10,0,4,0,8,11,13,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120313 : Forces 14 118 13 [1,6,0,10,0,4,0,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step154280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154281⟩, True.intro⟩, step154282⟩, True.intro⟩, step154283⟩, True.intro⟩, True.intro⟩, step154284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73219 : Forces 14 118 12 [1,6,0,10,0,4,0,8,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step120313
  decide +kernel

theorem step73220 : Forces 14 118 12 [1,6,0,10,0,4,0,8,0,11,9,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38564 : Forces 14 118 11 [1,6,0,10,0,4,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step73215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73216⟩, True.intro⟩, step73217⟩, True.intro⟩, step73218⟩, True.intro⟩, step73219⟩, step73220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38565 : Forces 14 118 11 [1,6,0,0,10,4,0,8,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step38566 : Forces 14 118 11 [1,6,0,0,0,4,10,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step73221 : Forces 14 118 12 [1,6,0,0,0,4,0,8,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73222 : Forces 14 118 12 [1,6,11,0,0,4,0,8,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step154285 : Forces 14 118 14 [1,6,0,11,0,4,0,8,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179029 : Forces 14 118 16 [1,6,13,11,0,4,0,8,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179030 : Forces 14 118 16 [1,6,13,11,15,4,0,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step179031 : Forces 14 118 16 [1,6,13,11,0,4,15,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step179032 : Forces 14 118 16 [1,6,13,11,0,4,0,8,10,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step170424 : Forces 14 118 15 [1,6,13,11,0,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179030⟩, True.intro⟩, step179031⟩, True.intro⟩, True.intro⟩, step179032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154286 : Forces 14 118 14 [1,6,13,11,0,4,0,8,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170424
  decide +kernel

theorem step179033 : Forces 14 118 16 [1,6,0,11,13,4,0,8,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184034 : Forces 14 118 17 [1,6,15,11,13,4,0,8,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184035 : Forces 14 118 17 [1,6,15,11,13,4,16,8,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step184036 : Forces 14 118 17 [1,6,15,11,13,4,0,8,10,16,9,3,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step179034 : Forces 14 118 16 [1,6,15,11,13,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step184034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184035⟩, True.intro⟩, True.intro⟩, step184036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179035 : Forces 14 118 16 [1,6,0,11,13,4,15,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179036 : Forces 14 118 16 [1,6,0,11,13,4,0,8,10,15,9,3,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step170425 : Forces 14 118 15 [1,6,0,11,13,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179035⟩, True.intro⟩, True.intro⟩, step179036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154287 : Forces 14 118 14 [1,6,0,11,13,4,0,8,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170425
  decide +kernel

theorem step179037 : Forces 14 118 16 [1,6,0,11,0,4,13,8,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179038 : Forces 14 118 16 [1,6,15,11,0,4,13,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step179039 : Forces 14 118 16 [1,6,0,11,15,4,13,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179040 : Forces 14 118 16 [1,6,0,11,0,4,13,8,10,15,9,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step170426 : Forces 14 118 15 [1,6,0,11,0,4,13,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179038⟩, True.intro⟩, step179039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154288 : Forces 14 118 14 [1,6,0,11,0,4,13,8,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170426
  decide +kernel

theorem step154289 : Forces 14 118 14 [1,6,0,11,0,4,0,8,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step120314 : Forces 14 118 13 [1,6,0,11,0,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step154285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154286⟩, True.intro⟩, step154287⟩, True.intro⟩, step154288⟩, True.intro⟩, True.intro⟩, step154289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73223 : Forces 14 118 12 [1,6,0,11,0,4,0,8,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step120314
  decide +kernel

theorem step73224 : Forces 14 118 12 [1,6,0,0,11,4,0,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step73225 : Forces 14 118 12 [1,6,0,0,0,4,11,8,10,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x6ca52452903cd24418820c2),(1428,p 0xa52869218c6)] ?_
  decide +kernel

theorem step73226 : Forces 14 118 12 [1,6,0,0,0,4,0,8,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38567 : Forces 14 118 11 [1,6,0,0,0,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step73221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73222⟩, step73223⟩, step73224⟩, True.intro⟩, step73225⟩, True.intro⟩, True.intro⟩, step73226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38568 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,10,9,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20736 : Forces 14 118 10 [1,6,0,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step38562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38563⟩, step38564⟩, step38565⟩, True.intro⟩, step38566⟩, True.intro⟩, step38567⟩, step38568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20737 : Forces 14 118 10 [1,6,0,0,0,4,0,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38569 : Forces 14 118 11 [1,6,9,0,0,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step73227 : Forces 14 118 12 [1,6,9,10,0,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step73228 : Forces 14 118 12 [1,6,9,10,11,4,0,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73229 : Forces 14 118 12 [1,6,9,10,0,4,11,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step73230 : Forces 14 118 12 [1,6,9,10,0,4,0,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step73231 : Forces 14 118 12 [1,6,9,10,0,4,0,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step73232 : Forces 14 118 12 [1,6,9,10,0,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38570 : Forces 14 118 11 [1,6,9,10,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73228⟩, True.intro⟩, step73229⟩, step73230⟩, True.intro⟩, step73231⟩, step73232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73233 : Forces 14 118 12 [1,6,9,0,10,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step73234 : Forces 14 118 12 [1,6,9,11,10,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step73235 : Forces 14 118 12 [1,6,9,0,10,4,11,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120315 : Forces 14 118 13 [1,6,9,0,10,4,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step120316 : Forces 14 118 13 [1,6,9,12,10,4,0,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step120317 : Forces 14 118 13 [1,6,9,0,10,4,12,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120318 : Forces 14 118 13 [1,6,9,0,10,4,0,11,8,12,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x1b356a1ab48d5a0a94730939478c41862083102),(357,p 0x1b356a1ab48b5a0a94730939478c41862083102),(715,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step120319 : Forces 14 118 13 [1,6,9,0,10,4,0,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73236 : Forces 14 118 12 [1,6,9,0,10,4,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120316⟩, True.intro⟩, True.intro⟩, step120317⟩, True.intro⟩, True.intro⟩, step120318⟩, step120319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120320 : Forces 14 118 13 [1,6,9,0,10,4,0,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step120321 : Forces 14 118 13 [1,6,9,12,10,4,0,0,8,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120322 : Forces 14 118 13 [1,6,9,0,10,4,12,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120323 : Forces 14 118 13 [1,6,9,0,10,4,0,12,8,11,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x1b356a1ab48d5a0a94730939478c41862083102),(357,p 0x1b356a1ab48b5a0a94730939478c41862083102),(715,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step120324 : Forces 14 118 13 [1,6,9,0,10,4,0,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73237 : Forces 14 118 12 [1,6,9,0,10,4,0,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120321⟩, True.intro⟩, True.intro⟩, step120322⟩, step120323⟩, True.intro⟩, True.intro⟩, step120324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73238 : Forces 14 118 12 [1,6,9,0,10,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38571 : Forces 14 118 11 [1,6,9,0,10,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73234⟩, True.intro⟩, True.intro⟩, step73235⟩, step73236⟩, True.intro⟩, step73237⟩, step73238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73239 : Forces 14 118 12 [1,6,9,0,0,4,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step120325 : Forces 14 118 13 [1,6,9,11,0,4,10,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step120326 : Forces 14 118 13 [1,6,9,11,12,4,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step120327 : Forces 14 118 13 [1,6,9,11,0,4,10,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120328 : Forces 14 118 13 [1,6,9,11,0,4,10,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120329 : Forces 14 118 13 [1,6,9,11,0,4,10,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73240 : Forces 14 118 12 [1,6,9,11,0,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120326⟩, True.intro⟩, True.intro⟩, step120327⟩, True.intro⟩, step120328⟩, step120329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73241 : Forces 14 118 12 [1,6,9,0,11,4,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step120330 : Forces 14 118 13 [1,6,9,0,0,4,10,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9029472278c41852082902),(2,p 0xdb6529229481e68841842082102),(2,p 0x1b294a1a2108)] ?_
  decide +kernel

theorem step120331 : Forces 14 118 13 [1,6,9,12,0,4,10,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step120332 : Forces 14 118 13 [1,6,9,0,12,4,10,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step154290 : Forces 14 118 14 [1,6,9,0,0,4,10,11,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154291 : Forces 14 118 14 [1,6,9,13,0,4,10,11,8,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step154292 : Forces 14 118 14 [1,6,9,0,13,4,10,11,8,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step154293 : Forces 14 118 14 [1,6,9,0,0,4,10,11,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120333 : Forces 14 118 13 [1,6,9,0,0,4,10,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step154290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154291⟩, step154292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120334 : Forces 14 118 13 [1,6,9,0,0,4,10,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73242 : Forces 14 118 12 [1,6,9,0,0,4,10,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120331⟩, step120332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120333⟩, step120334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120335 : Forces 14 118 13 [1,6,9,0,0,4,10,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154294 : Forces 14 118 14 [1,6,9,12,0,4,10,0,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154295 : Forces 14 118 14 [1,6,9,12,13,4,10,0,8,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step154296 : Forces 14 118 14 [1,6,9,12,0,4,10,13,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step154297 : Forces 14 118 14 [1,6,9,12,0,4,10,0,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120336 : Forces 14 118 13 [1,6,9,12,0,4,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step154294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154295⟩, True.intro⟩, True.intro⟩, step154296⟩, True.intro⟩, True.intro⟩, step154297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120337 : Forces 14 118 13 [1,6,9,0,12,4,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step154298 : Forces 14 118 14 [1,6,9,0,0,4,10,12,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154299 : Forces 14 118 14 [1,6,9,13,0,4,10,12,8,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step154300 : Forces 14 118 14 [1,6,9,0,13,4,10,12,8,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step154301 : Forces 14 118 14 [1,6,9,0,0,4,10,12,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120338 : Forces 14 118 13 [1,6,9,0,0,4,10,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step154298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154299⟩, step154300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120339 : Forces 14 118 13 [1,6,9,0,0,4,10,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73243 : Forces 14 118 12 [1,6,9,0,0,4,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120336⟩, step120337⟩, True.intro⟩, True.intro⟩, step120338⟩, True.intro⟩, True.intro⟩, step120339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73244 : Forces 14 118 12 [1,6,9,0,0,4,10,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38572 : Forces 14 118 11 [1,6,9,0,0,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73240⟩, step73241⟩, True.intro⟩, True.intro⟩, step73242⟩, True.intro⟩, step73243⟩, step73244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73245 : Forces 14 118 12 [1,6,9,0,0,4,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step120340 : Forces 14 118 13 [1,6,9,11,0,4,0,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step120341 : Forces 14 118 13 [1,6,9,11,12,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120342 : Forces 14 118 13 [1,6,9,11,0,4,12,10,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step120343 : Forces 14 118 13 [1,6,9,11,0,4,0,10,8,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120344 : Forces 14 118 13 [1,6,9,11,0,4,0,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73246 : Forces 14 118 12 [1,6,9,11,0,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120341⟩, True.intro⟩, step120342⟩, True.intro⟩, True.intro⟩, step120343⟩, step120344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73247 : Forces 14 118 12 [1,6,9,0,11,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73248 : Forces 14 118 12 [1,6,9,0,0,4,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120345 : Forces 14 118 13 [1,6,9,0,0,4,0,10,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step154302 : Forces 14 118 14 [1,6,9,12,0,4,0,10,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154303 : Forces 14 118 14 [1,6,9,12,13,4,0,10,8,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step154304 : Forces 14 118 14 [1,6,9,12,0,4,13,10,8,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step154305 : Forces 14 118 14 [1,6,9,12,0,4,0,10,8,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step120346 : Forces 14 118 13 [1,6,9,12,0,4,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step154302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154303⟩, True.intro⟩, step154304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120347 : Forces 14 118 13 [1,6,9,0,12,4,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120348 : Forces 14 118 13 [1,6,9,0,0,4,12,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120349 : Forces 14 118 13 [1,6,9,0,0,4,0,10,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73249 : Forces 14 118 12 [1,6,9,0,0,4,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120346⟩, step120347⟩, True.intro⟩, step120348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73250 : Forces 14 118 12 [1,6,9,0,0,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38573 : Forces 14 118 11 [1,6,9,0,0,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73246⟩, step73247⟩, True.intro⟩, step73248⟩, True.intro⟩, True.intro⟩, step73249⟩, step73250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73251 : Forces 14 118 12 [1,6,9,0,0,4,0,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step120350 : Forces 14 118 13 [1,6,9,11,0,4,0,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step120351 : Forces 14 118 13 [1,6,9,11,12,4,0,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120352 : Forces 14 118 13 [1,6,9,11,0,4,12,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120353 : Forces 14 118 13 [1,6,9,11,0,4,0,12,8,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120354 : Forces 14 118 13 [1,6,9,11,0,4,0,0,8,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73252 : Forces 14 118 12 [1,6,9,11,0,4,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120351⟩, True.intro⟩, step120352⟩, step120353⟩, True.intro⟩, True.intro⟩, step120354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73253 : Forces 14 118 12 [1,6,9,0,11,4,0,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73254 : Forces 14 118 12 [1,6,9,0,0,4,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120355 : Forces 14 118 13 [1,6,9,0,0,4,0,11,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step154306 : Forces 14 118 14 [1,6,9,12,0,4,0,11,8,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154307 : Forces 14 118 14 [1,6,9,12,13,4,0,11,8,10,0,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step154308 : Forces 14 118 14 [1,6,9,12,0,4,13,11,8,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step154309 : Forces 14 118 14 [1,6,9,12,0,4,0,11,8,10,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120356 : Forces 14 118 13 [1,6,9,12,0,4,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step154306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154307⟩, True.intro⟩, step154308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120357 : Forces 14 118 13 [1,6,9,0,12,4,0,11,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120358 : Forces 14 118 13 [1,6,9,0,0,4,12,11,8,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120359 : Forces 14 118 13 [1,6,9,0,0,4,0,11,8,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73255 : Forces 14 118 12 [1,6,9,0,0,4,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120356⟩, step120357⟩, True.intro⟩, step120358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73256 : Forces 14 118 12 [1,6,9,0,0,4,0,0,8,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38574 : Forces 14 118 11 [1,6,9,0,0,4,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step73251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73252⟩, step73253⟩, True.intro⟩, step73254⟩, step73255⟩, True.intro⟩, True.intro⟩, step73256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38575 : Forces 14 118 11 [1,6,9,0,0,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20738 : Forces 14 118 10 [1,6,9,0,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step38569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38570⟩, step38571⟩, True.intro⟩, step38572⟩, step38573⟩, True.intro⟩, step38574⟩, step38575⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
