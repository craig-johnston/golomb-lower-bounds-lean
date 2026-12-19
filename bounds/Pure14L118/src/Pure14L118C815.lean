import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38471 : Forces 14 118 11 [1,6,0,0,8,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step72951 : Forces 14 118 12 [1,6,10,0,8,4,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72952 : Forces 14 118 12 [1,6,10,11,8,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step72953 : Forces 14 118 12 [1,6,10,0,8,4,11,9,0,0,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x36db65250292712930949488e41862083102),(1852,p 0x6d55494a02908),(371,p 0x1b5494a42908)] ?_
  decide +kernel

theorem step153969 : Forces 14 118 14 [1,6,10,0,8,4,0,9,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step153970 : Forces 14 118 14 [1,6,10,13,8,4,0,9,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step153971 : Forces 14 118 14 [1,6,10,0,8,4,13,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step170242 : Forces 14 118 15 [1,6,10,0,8,4,0,9,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170243 : Forces 14 118 15 [1,6,10,14,8,4,0,9,11,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step178969 : Forces 14 118 16 [1,6,10,0,8,4,14,9,11,13,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178970 : Forces 14 118 16 [1,6,10,15,8,4,14,9,11,13,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step178971 : Forces 14 118 16 [1,6,10,0,8,4,14,9,11,13,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170244 : Forces 14 118 15 [1,6,10,0,8,4,14,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step178969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170245 : Forces 14 118 15 [1,6,10,0,8,4,0,9,11,13,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153972 : Forces 14 118 14 [1,6,10,0,8,4,0,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step170242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170243⟩, True.intro⟩, True.intro⟩, step170244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153973 : Forces 14 118 14 [1,6,10,0,8,4,0,9,11,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120087 : Forces 14 118 13 [1,6,10,0,8,4,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step153969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153970⟩, True.intro⟩, True.intro⟩, step153971⟩, True.intro⟩, True.intro⟩, step153972⟩, step153973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72954 : Forces 14 118 12 [1,6,10,0,8,4,0,9,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120087
  decide +kernel

theorem step153974 : Forces 14 118 14 [1,6,10,0,8,4,0,9,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153975 : Forces 14 118 14 [1,6,10,13,8,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153976 : Forces 14 118 14 [1,6,10,0,8,4,13,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step170246 : Forces 14 118 15 [1,6,10,0,8,4,0,9,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170247 : Forces 14 118 15 [1,6,10,14,8,4,0,9,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step178972 : Forces 14 118 16 [1,6,10,0,8,4,14,9,13,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178973 : Forces 14 118 16 [1,6,10,15,8,4,14,9,13,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step178974 : Forces 14 118 16 [1,6,10,0,8,4,14,9,13,11,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step170248 : Forces 14 118 15 [1,6,10,0,8,4,14,9,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step178972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170249 : Forces 14 118 15 [1,6,10,0,8,4,0,9,13,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153977 : Forces 14 118 14 [1,6,10,0,8,4,0,9,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step170246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170247⟩, True.intro⟩, True.intro⟩, step170248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153978 : Forces 14 118 14 [1,6,10,0,8,4,0,9,0,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120088 : Forces 14 118 13 [1,6,10,0,8,4,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153975⟩, True.intro⟩, True.intro⟩, step153976⟩, True.intro⟩, step153977⟩, True.intro⟩, step153978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72955 : Forces 14 118 12 [1,6,10,0,8,4,0,9,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120088
  decide +kernel

theorem step72956 : Forces 14 118 12 [1,6,10,0,8,4,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38472 : Forces 14 118 11 [1,6,10,0,8,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72952⟩, True.intro⟩, True.intro⟩, step72953⟩, True.intro⟩, step72954⟩, step72955⟩, step72956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38473 : Forces 14 118 11 [1,6,0,10,8,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730939441c834618830c2),(1,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38474 : Forces 14 118 11 [1,6,0,0,8,4,10,9,0,0,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x6db6cc4a0524e29261492913c718838c2),(1714,p 0xdaea92940d1c318818c2),(571,p 0x5494a418c6)] ?_
  decide +kernel

theorem step72957 : Forces 14 118 12 [1,6,0,0,8,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step153979 : Forces 14 118 14 [1,6,11,0,8,4,0,9,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step153980 : Forces 14 118 14 [1,6,11,13,8,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step153981 : Forces 14 118 14 [1,6,11,0,8,4,13,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step170250 : Forces 14 118 15 [1,6,11,0,8,4,0,9,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170251 : Forces 14 118 15 [1,6,11,14,8,4,0,9,10,13,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step170252 : Forces 14 118 15 [1,6,11,0,8,4,14,9,10,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step170253 : Forces 14 118 15 [1,6,11,0,8,4,0,9,10,13,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153982 : Forces 14 118 14 [1,6,11,0,8,4,0,9,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step170250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170251⟩, True.intro⟩, True.intro⟩, step170252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153983 : Forces 14 118 14 [1,6,11,0,8,4,0,9,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120089 : Forces 14 118 13 [1,6,11,0,8,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step153979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153980⟩, True.intro⟩, True.intro⟩, step153981⟩, True.intro⟩, True.intro⟩, step153982⟩, step153983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72958 : Forces 14 118 12 [1,6,11,0,8,4,0,9,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120089
  decide +kernel

theorem step72959 : Forces 14 118 12 [1,6,0,11,8,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step72960 : Forces 14 118 12 [1,6,0,0,8,4,11,9,10,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36d9aa48d520528e294614a2913c618830c2),(113,p 0x1b6cd5246290294714a3113c618830c2),(735,p 0x36c94a48d24318818c2),(565,p 0x36a94a48b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step72961 : Forces 14 118 12 [1,6,0,0,8,4,0,9,10,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step153984 : Forces 14 118 14 [1,6,0,0,8,4,0,9,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step153985 : Forces 14 118 14 [1,6,13,0,8,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step153986 : Forces 14 118 14 [1,6,0,13,8,4,0,9,10,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step153987 : Forces 14 118 14 [1,6,0,0,8,4,13,9,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step153988 : Forces 14 118 14 [1,6,0,0,8,4,0,9,10,13,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x1528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step120090 : Forces 14 118 13 [1,6,0,0,8,4,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step153984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153985⟩, step153986⟩, True.intro⟩, True.intro⟩, step153987⟩, True.intro⟩, True.intro⟩, step153988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72962 : Forces 14 118 12 [1,6,0,0,8,4,0,9,10,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step120090
  decide +kernel

theorem step38475 : Forces 14 118 11 [1,6,0,0,8,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72958⟩, step72959⟩, True.intro⟩, True.intro⟩, step72960⟩, True.intro⟩, True.intro⟩, step72961⟩, step72962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72963 : Forces 14 118 12 [1,6,0,0,8,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step153989 : Forces 14 118 14 [1,6,11,0,8,4,0,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153990 : Forces 14 118 14 [1,6,11,13,8,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153991 : Forces 14 118 14 [1,6,11,0,8,4,13,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step170254 : Forces 14 118 15 [1,6,11,0,8,4,0,9,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170255 : Forces 14 118 15 [1,6,11,14,8,4,0,9,13,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step170256 : Forces 14 118 15 [1,6,11,0,8,4,14,9,13,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step170257 : Forces 14 118 15 [1,6,11,0,8,4,0,9,13,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153992 : Forces 14 118 14 [1,6,11,0,8,4,0,9,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step170254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170255⟩, True.intro⟩, True.intro⟩, step170256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153993 : Forces 14 118 14 [1,6,11,0,8,4,0,9,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120091 : Forces 14 118 13 [1,6,11,0,8,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153990⟩, True.intro⟩, True.intro⟩, step153991⟩, True.intro⟩, step153992⟩, True.intro⟩, step153993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72964 : Forces 14 118 12 [1,6,11,0,8,4,0,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120091
  decide +kernel

theorem step72965 : Forces 14 118 12 [1,6,0,11,8,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c834618830c2),(555,p 0x1b356a2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step153994 : Forces 14 118 14 [1,6,0,0,8,4,11,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step153995 : Forces 14 118 14 [1,6,13,0,8,4,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step153996 : Forces 14 118 14 [1,6,0,13,8,4,11,9,0,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d281493894984a4a34618830c2),(2,p 0xd9ab51b29281493894984a4a34518828c2),(2,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step153997 : Forces 14 118 14 [1,6,0,0,8,4,11,9,13,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step153998 : Forces 14 118 14 [1,6,0,0,8,4,11,9,0,10,13,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step120092 : Forces 14 118 13 [1,6,0,0,8,4,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153995⟩, step153996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153997⟩, True.intro⟩, step153998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72966 : Forces 14 118 12 [1,6,0,0,8,4,11,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120092
  decide +kernel

theorem step72967 : Forces 14 118 12 [1,6,0,0,8,4,0,9,11,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step72968 : Forces 14 118 12 [1,6,0,0,8,4,0,9,0,10,11,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9a941524e612728f34618830c2),(869,p 0xa9294111ce60e728d24318818c2),(435,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38476 : Forces 14 118 11 [1,6,0,0,8,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72964⟩, step72965⟩, True.intro⟩, True.intro⟩, step72966⟩, True.intro⟩, step72967⟩, True.intro⟩, step72968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38477 : Forces 14 118 11 [1,6,0,0,8,4,0,9,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step20717 : Forces 14 118 10 [1,6,0,0,8,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38472⟩, step38473⟩, True.intro⟩, True.intro⟩, step38474⟩, True.intro⟩, step38475⟩, step38476⟩, step38477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38478 : Forces 14 118 11 [1,6,0,0,8,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step72969 : Forces 14 118 12 [1,6,10,0,8,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step72970 : Forces 14 118 12 [1,6,10,11,8,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step72971 : Forces 14 118 12 [1,6,10,0,8,4,11,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa495290712830941478c41862083102),(385,p 0x6ca5284210),(1923,p 0x5ca5284210)] ?_
  decide +kernel

theorem step153999 : Forces 14 118 14 [1,6,10,0,8,4,0,11,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step154000 : Forces 14 118 14 [1,6,10,13,8,4,0,11,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step154001 : Forces 14 118 14 [1,6,10,0,8,4,13,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step170258 : Forces 14 118 15 [1,6,10,0,8,4,0,11,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170259 : Forces 14 118 15 [1,6,10,14,8,4,0,11,9,13,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step178975 : Forces 14 118 16 [1,6,10,0,8,4,14,11,9,13,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178976 : Forces 14 118 16 [1,6,10,15,8,4,14,11,9,13,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step178977 : Forces 14 118 16 [1,6,10,0,8,4,14,11,9,13,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170260 : Forces 14 118 15 [1,6,10,0,8,4,14,11,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step178975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170261 : Forces 14 118 15 [1,6,10,0,8,4,0,11,9,13,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154002 : Forces 14 118 14 [1,6,10,0,8,4,0,11,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170259⟩, True.intro⟩, True.intro⟩, step170260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154003 : Forces 14 118 14 [1,6,10,0,8,4,0,11,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120093 : Forces 14 118 13 [1,6,10,0,8,4,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step153999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154000⟩, True.intro⟩, True.intro⟩, step154001⟩, True.intro⟩, True.intro⟩, step154002⟩, step154003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72972 : Forces 14 118 12 [1,6,10,0,8,4,0,11,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120093
  decide +kernel

theorem step154004 : Forces 14 118 14 [1,6,10,0,8,4,0,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step154005 : Forces 14 118 14 [1,6,10,13,8,4,0,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step154006 : Forces 14 118 14 [1,6,10,0,8,4,13,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step170262 : Forces 14 118 15 [1,6,10,0,8,4,0,13,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170263 : Forces 14 118 15 [1,6,10,14,8,4,0,13,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step178978 : Forces 14 118 16 [1,6,10,0,8,4,14,13,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178979 : Forces 14 118 16 [1,6,10,15,8,4,14,13,9,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step178980 : Forces 14 118 16 [1,6,10,0,8,4,14,13,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170264 : Forces 14 118 15 [1,6,10,0,8,4,14,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step178978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170265 : Forces 14 118 15 [1,6,10,0,8,4,0,13,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154007 : Forces 14 118 14 [1,6,10,0,8,4,0,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step170262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170263⟩, True.intro⟩, True.intro⟩, step170264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154008 : Forces 14 118 14 [1,6,10,0,8,4,0,0,9,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120094 : Forces 14 118 13 [1,6,10,0,8,4,0,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154005⟩, True.intro⟩, True.intro⟩, step154006⟩, step154007⟩, True.intro⟩, True.intro⟩, step154008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72973 : Forces 14 118 12 [1,6,10,0,8,4,0,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120094
  decide +kernel

theorem step72974 : Forces 14 118 12 [1,6,10,0,8,4,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38479 : Forces 14 118 11 [1,6,10,0,8,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72970⟩, True.intro⟩, True.intro⟩, step72971⟩, step72972⟩, True.intro⟩, step72973⟩, step72974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38480 : Forces 14 118 11 [1,6,0,10,8,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step72975 : Forces 14 118 12 [1,6,0,0,8,4,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step72976 : Forces 14 118 12 [1,6,11,0,8,4,10,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa495290712830941478c41862083102),(1538,p 0xdaa52924c841c2908),(257,p 0x36a94a4884202108),(1282,p 0x5294)] ?_
  decide +kernel

theorem step72977 : Forces 14 118 12 [1,6,0,11,8,4,10,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(342,p 0x36d9aa49b29071483094144a083c618830c2),(513,p 0x1b6cd524a928389418420a34518828c2),(427,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step72978 : Forces 14 118 12 [1,6,0,0,8,4,10,11,9,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36d9aa48d520528e294614a2913c618830c2),(113,p 0x1b6cd5246290294714a3113c618830c2),(735,p 0x36c94a48d24318818c2),(565,p 0x36a94a48b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step154009 : Forces 14 118 14 [1,6,0,0,8,4,10,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154010 : Forces 14 118 14 [1,6,13,0,8,4,10,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154011 : Forces 14 118 14 [1,6,0,13,8,4,10,0,9,11,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab499290714830941442083c618830c2),(66,p 0xd9ab50d5a4a928389418420a34618830c2),(724,p 0xd9ab50d5a4a928389418420a34418820c2)] ?_
  decide +kernel

theorem step154012 : Forces 14 118 14 [1,6,0,0,8,4,10,13,9,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step154013 : Forces 14 118 14 [1,6,0,0,8,4,10,0,9,11,13,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step120095 : Forces 14 118 13 [1,6,0,0,8,4,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154010⟩, step154011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154012⟩, True.intro⟩, True.intro⟩, step154013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72979 : Forces 14 118 12 [1,6,0,0,8,4,10,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120095
  decide +kernel

theorem step72980 : Forces 14 118 12 [1,6,0,0,8,4,10,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38481 : Forces 14 118 11 [1,6,0,0,8,4,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72976⟩, step72977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72978⟩, True.intro⟩, step72979⟩, step72980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72981 : Forces 14 118 12 [1,6,0,0,8,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step154014 : Forces 14 118 14 [1,6,11,0,8,4,0,10,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step154015 : Forces 14 118 14 [1,6,11,13,8,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step154016 : Forces 14 118 14 [1,6,11,0,8,4,13,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step154017 : Forces 14 118 14 [1,6,11,0,8,4,0,10,9,13,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step154018 : Forces 14 118 14 [1,6,11,0,8,4,0,10,9,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120096 : Forces 14 118 13 [1,6,11,0,8,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step154014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154015⟩, True.intro⟩, True.intro⟩, step154016⟩, True.intro⟩, True.intro⟩, step154017⟩, step154018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72982 : Forces 14 118 12 [1,6,11,0,8,4,0,10,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120096
  decide +kernel

theorem step72983 : Forces 14 118 12 [1,6,0,11,8,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step72984 : Forces 14 118 12 [1,6,0,0,8,4,11,10,9,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step72985 : Forces 14 118 12 [1,6,0,0,8,4,0,10,9,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step154019 : Forces 14 118 14 [1,6,0,0,8,4,0,10,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step154020 : Forces 14 118 14 [1,6,13,0,8,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step154021 : Forces 14 118 14 [1,6,0,13,8,4,0,10,9,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step154022 : Forces 14 118 14 [1,6,0,0,8,4,13,10,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step154023 : Forces 14 118 14 [1,6,0,0,8,4,0,10,9,13,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x1528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step120097 : Forces 14 118 13 [1,6,0,0,8,4,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step154019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154020⟩, step154021⟩, True.intro⟩, True.intro⟩, step154022⟩, True.intro⟩, True.intro⟩, step154023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72986 : Forces 14 118 12 [1,6,0,0,8,4,0,10,9,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step120097
  decide +kernel

theorem step38482 : Forces 14 118 11 [1,6,0,0,8,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72982⟩, step72983⟩, True.intro⟩, True.intro⟩, step72984⟩, True.intro⟩, True.intro⟩, step72985⟩, step72986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72987 : Forces 14 118 12 [1,6,0,0,8,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step154024 : Forces 14 118 14 [1,6,11,0,8,4,0,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step154025 : Forces 14 118 14 [1,6,11,13,8,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step154026 : Forces 14 118 14 [1,6,11,0,8,4,13,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step154027 : Forces 14 118 14 [1,6,11,0,8,4,0,13,9,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step154028 : Forces 14 118 14 [1,6,11,0,8,4,0,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120098 : Forces 14 118 13 [1,6,11,0,8,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154025⟩, True.intro⟩, True.intro⟩, step154026⟩, step154027⟩, True.intro⟩, True.intro⟩, step154028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72988 : Forces 14 118 12 [1,6,11,0,8,4,0,0,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120098
  decide +kernel

theorem step72989 : Forces 14 118 12 [1,6,0,11,8,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step154029 : Forces 14 118 14 [1,6,0,0,8,4,11,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154030 : Forces 14 118 14 [1,6,13,0,8,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154031 : Forces 14 118 14 [1,6,0,13,8,4,11,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab499290714830941442083c618830c2),(66,p 0xd9ab50d5a4a928389418420a34618830c2),(724,p 0xd9ab50d5a4a928389418420a34418820c2)] ?_
  decide +kernel

theorem step170266 : Forces 14 118 15 [1,6,0,0,8,4,11,13,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step184021 : Forces 14 118 17 [1,6,14,0,8,4,11,13,9,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184022 : Forces 14 118 17 [1,6,14,16,8,4,11,13,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step184023 : Forces 14 118 17 [1,6,14,0,8,4,11,13,9,10,16,3,2] [] Required := by
  refine collision 0 3 10 13 21 ?_
  decide +kernel

theorem step178981 : Forces 14 118 16 [1,6,14,0,8,4,11,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step184021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170267 : Forces 14 118 15 [1,6,14,0,8,4,11,13,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step178981
  decide +kernel

theorem step170268 : Forces 14 118 15 [1,6,0,14,8,4,11,13,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step170269 : Forces 14 118 15 [1,6,0,0,8,4,11,13,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154032 : Forces 14 118 14 [1,6,0,0,8,4,11,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step170266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170267⟩, step170268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154033 : Forces 14 118 14 [1,6,0,0,8,4,11,0,9,10,13,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step120099 : Forces 14 118 13 [1,6,0,0,8,4,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154030⟩, step154031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154032⟩, True.intro⟩, True.intro⟩, step154033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72990 : Forces 14 118 12 [1,6,0,0,8,4,11,0,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120099
  decide +kernel

theorem step72991 : Forces 14 118 12 [1,6,0,0,8,4,0,11,9,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72992 : Forces 14 118 12 [1,6,0,0,8,4,0,0,9,10,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x6d524e612728f34618830c2),(1,p 0x4d120e60e728d2c318818c2),(1,p 0x4d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38483 : Forces 14 118 11 [1,6,0,0,8,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step72987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72988⟩, step72989⟩, True.intro⟩, True.intro⟩, step72990⟩, step72991⟩, True.intro⟩, True.intro⟩, step72992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38484 : Forces 14 118 11 [1,6,0,0,8,4,0,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce71218c6)] ?_
  decide +kernel

theorem step20718 : Forces 14 118 10 [1,6,0,0,8,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38479⟩, step38480⟩, True.intro⟩, True.intro⟩, step38481⟩, step38482⟩, True.intro⟩, step38483⟩, step38484⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
