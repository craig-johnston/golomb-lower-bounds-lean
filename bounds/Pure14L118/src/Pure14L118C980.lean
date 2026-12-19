import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22257 : Forces 14 118 10 [3,1,0,0,0,0,0,5,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step22258 : Forces 14 118 10 [3,1,9,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step41666 : Forces 14 118 11 [3,1,0,9,0,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step41667 : Forces 14 118 11 [3,1,10,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(517,p 0x36d9694154d11ca40c51852882942),(62,p 0x36b9494134511ca40a51852882942),(27,p 0x36b94941344f18a40a51852882942),(418,p 0x6d729282689e3148),(27,p 0x6d725282679e3148),(10,p 0x65325282279a3148),(99,p 0x5d325282279a2948),(275,p 0x154c94a089e314a),(89,p 0x154c94a089a314a),(10,p 0x5494a489a294a),(179,p 0x94a479a294a)] ?_
  decide +kernel

theorem step79790 : Forces 14 118 12 [3,1,0,9,10,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step79791 : Forces 14 118 12 [3,1,11,9,10,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step127883 : Forces 14 118 13 [3,1,0,9,10,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127884 : Forces 14 118 13 [3,1,12,9,10,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172431 : Forces 14 118 15 [3,1,0,9,10,11,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172432 : Forces 14 118 15 [3,1,14,9,10,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172433 : Forces 14 118 15 [3,1,0,9,10,11,12,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step172434 : Forces 14 118 15 [3,1,0,9,10,11,12,5,0,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step158258 : Forces 14 118 14 [3,1,0,9,10,11,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step172431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172433⟩, step172434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127885 : Forces 14 118 13 [3,1,0,9,10,11,12,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158258
  decide +kernel

theorem step127886 : Forces 14 118 13 [3,1,0,9,10,11,0,5,12,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127887 : Forces 14 118 13 [3,1,0,9,10,11,0,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step79792 : Forces 14 118 12 [3,1,0,9,10,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127885⟩, True.intro⟩, step127886⟩, step127887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127888 : Forces 14 118 13 [3,1,0,9,10,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127889 : Forces 14 118 13 [3,1,12,9,10,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172435 : Forces 14 118 15 [3,1,0,9,10,12,11,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172436 : Forces 14 118 15 [3,1,14,9,10,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172437 : Forces 14 118 15 [3,1,0,9,10,12,11,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step172438 : Forces 14 118 15 [3,1,0,9,10,12,11,5,0,14,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x54a4a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step158259 : Forces 14 118 14 [3,1,0,9,10,12,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step172435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172437⟩, step172438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127890 : Forces 14 118 13 [3,1,0,9,10,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158259
  decide +kernel

theorem step127891 : Forces 14 118 13 [3,1,0,9,10,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 2 [(2,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step127892 : Forces 14 118 13 [3,1,0,9,10,0,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step79793 : Forces 14 118 12 [3,1,0,9,10,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127889⟩, True.intro⟩, True.intro⟩, step127890⟩, True.intro⟩, True.intro⟩, step127891⟩, step127892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79794 : Forces 14 118 12 [3,1,0,9,10,0,0,5,11,0,7,6,2] [] Required := by
  refine priced 10004 [(444,p 0x1b35491aa4174c9314418834618828c2),(223,p 0x1b35491aa4154c8314418834618828c2),(666,p 0xa52889a318a1c318818c2),(223,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step79795 : Forces 14 118 12 [3,1,0,9,10,0,0,5,0,11,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9a941544831431882c518828c2),(1111,p 0xa949413447314318824418820c2)] ?_
  decide +kernel

theorem step41668 : Forces 14 118 11 [3,1,0,9,10,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79791⟩, True.intro⟩, True.intro⟩, step79792⟩, step79793⟩, True.intro⟩, step79794⟩, step79795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79796 : Forces 14 118 12 [3,1,0,9,0,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79797 : Forces 14 118 12 [3,1,11,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step127893 : Forces 14 118 13 [3,1,0,9,11,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127894 : Forces 14 118 13 [3,1,12,9,11,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172439 : Forces 14 118 15 [3,1,0,9,11,10,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172440 : Forces 14 118 15 [3,1,14,9,11,10,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184599 : Forces 14 118 17 [3,1,0,9,11,10,12,5,14,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184600 : Forces 14 118 17 [3,1,16,9,11,10,12,5,14,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step184601 : Forces 14 118 17 [3,1,0,9,11,10,12,5,14,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step180233 : Forces 14 118 16 [3,1,0,9,11,10,12,5,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step184599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172441 : Forces 14 118 15 [3,1,0,9,11,10,12,5,14,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step180233
  decide +kernel

theorem step172442 : Forces 14 118 15 [3,1,0,9,11,10,12,5,0,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step158260 : Forces 14 118 14 [3,1,0,9,11,10,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step172439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172441⟩, step172442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127895 : Forces 14 118 13 [3,1,0,9,11,10,12,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158260
  decide +kernel

theorem step127896 : Forces 14 118 13 [3,1,0,9,11,10,0,5,12,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127897 : Forces 14 118 13 [3,1,0,9,11,10,0,5,0,12,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0x6cd4a0a92730839439c834618828c2),(869,p 0x2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step79798 : Forces 14 118 12 [3,1,0,9,11,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127895⟩, True.intro⟩, step127896⟩, step127897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127898 : Forces 14 118 13 [3,1,0,9,0,10,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127899 : Forces 14 118 13 [3,1,12,9,0,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127900 : Forces 14 118 13 [3,1,0,9,12,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172443 : Forces 14 118 15 [3,1,0,9,0,10,11,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172444 : Forces 14 118 15 [3,1,14,9,0,10,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step186774 : Forces 14 118 19 [3,1,0,9,14,10,11,5,12,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186775 : Forces 14 118 19 [3,1,18,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step186776 : Forces 14 118 19 [3,1,0,9,14,10,11,5,12,18,7,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step186329 : Forces 14 118 18 [3,1,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step186774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184602 : Forces 14 118 17 [3,1,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step186329
  decide +kernel

theorem step180234 : Forces 14 118 16 [3,1,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step184602
  decide +kernel

theorem step172445 : Forces 14 118 15 [3,1,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step180234
  decide +kernel

theorem step172446 : Forces 14 118 15 [3,1,0,9,0,10,11,5,12,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step158261 : Forces 14 118 14 [3,1,0,9,0,10,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step172443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172444⟩, True.intro⟩, step172445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127901 : Forces 14 118 13 [3,1,0,9,0,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158261
  decide +kernel

theorem step127902 : Forces 14 118 13 [3,1,0,9,0,10,11,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step79799 : Forces 14 118 12 [3,1,0,9,0,10,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127899⟩, True.intro⟩, step127900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127901⟩, step127902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127903 : Forces 14 118 13 [3,1,0,9,0,10,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127904 : Forces 14 118 13 [3,1,12,9,0,10,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172447 : Forces 14 118 15 [3,1,0,9,12,10,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172448 : Forces 14 118 15 [3,1,14,9,12,10,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step186330 : Forces 14 118 18 [3,1,0,9,12,10,14,5,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186331 : Forces 14 118 18 [3,1,17,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step186332 : Forces 14 118 18 [3,1,0,9,12,10,14,5,11,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step184603 : Forces 14 118 17 [3,1,0,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step186330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180235 : Forces 14 118 16 [3,1,0,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step184603
  decide +kernel

theorem step172449 : Forces 14 118 15 [3,1,0,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step180235
  decide +kernel

theorem step172450 : Forces 14 118 15 [3,1,0,9,12,10,0,5,11,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step158262 : Forces 14 118 14 [3,1,0,9,12,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step172447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172449⟩, True.intro⟩, True.intro⟩, step172450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127905 : Forces 14 118 13 [3,1,0,9,12,10,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158262
  decide +kernel

theorem step172451 : Forces 14 118 15 [3,1,0,9,0,10,12,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172452 : Forces 14 118 15 [3,1,14,9,0,10,12,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step186777 : Forces 14 118 19 [3,1,0,9,14,10,12,5,11,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186778 : Forces 14 118 19 [3,1,18,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step186779 : Forces 14 118 19 [3,1,0,9,14,10,12,5,11,18,7,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step186333 : Forces 14 118 18 [3,1,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step186777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184604 : Forces 14 118 17 [3,1,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step186333
  decide +kernel

theorem step180236 : Forces 14 118 16 [3,1,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step184604
  decide +kernel

theorem step172453 : Forces 14 118 15 [3,1,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step180236
  decide +kernel

theorem step172454 : Forces 14 118 15 [3,1,0,9,0,10,12,5,11,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step158263 : Forces 14 118 14 [3,1,0,9,0,10,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step172451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172452⟩, True.intro⟩, step172453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127906 : Forces 14 118 13 [3,1,0,9,0,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158263
  decide +kernel

theorem step127907 : Forces 14 118 13 [3,1,0,9,0,10,0,5,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79800 : Forces 14 118 12 [3,1,0,9,0,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step127903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127904⟩, True.intro⟩, step127905⟩, True.intro⟩, step127906⟩, True.intro⟩, True.intro⟩, step127907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79801 : Forces 14 118 12 [3,1,0,9,0,10,0,5,0,11,7,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41669 : Forces 14 118 11 [3,1,0,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79797⟩, True.intro⟩, step79798⟩, True.intro⟩, step79799⟩, True.intro⟩, step79800⟩, step79801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41670 : Forces 14 118 11 [3,1,0,9,0,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step41671 : Forces 14 118 11 [3,1,0,9,0,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step41672 : Forces 14 118 11 [3,1,0,9,0,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282279a29481c318818c2)] ?_
  decide +kernel

theorem step22259 : Forces 14 118 10 [3,1,0,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step41666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41667⟩, True.intro⟩, step41668⟩, step41669⟩, step41670⟩, True.intro⟩, step41671⟩, step41672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41673 : Forces 14 118 11 [3,1,0,0,9,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step41674 : Forces 14 118 11 [3,1,10,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x36b94941344731458a41852082902),(526,p 0x2e99294113c63142108),(526,p 0xba64a504463182108),(527,p 0xaa64a504463182108)] ?_
  decide +kernel

theorem step79802 : Forces 14 118 12 [3,1,0,10,9,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step79803 : Forces 14 118 12 [3,1,11,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79804 : Forces 14 118 12 [3,1,0,10,9,11,0,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1b6cd4a0a92730839441c834618828c2),(1177,p 0x5d325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127908 : Forces 14 118 13 [3,1,0,10,9,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127909 : Forces 14 118 13 [3,1,12,10,9,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127910 : Forces 14 118 13 [3,1,0,10,9,12,11,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x36d96940a49c4a4c2c518828c2),(1333,p 0xba64a501c318818c2)] ?_
  decide +kernel

theorem step127911 : Forces 14 118 13 [3,1,0,10,9,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 2 [(2,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step127912 : Forces 14 118 13 [3,1,0,10,9,0,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step79805 : Forces 14 118 12 [3,1,0,10,9,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127909⟩, True.intro⟩, True.intro⟩, step127910⟩, True.intro⟩, True.intro⟩, step127911⟩, step127912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79806 : Forces 14 118 12 [3,1,0,10,9,0,0,5,11,0,7,6,2] [] Required := by
  refine priced 10004 [(444,p 0x1b35491aa4174c9314418834618828c2),(223,p 0x1b35491aa4154c8314418834618828c2),(666,p 0xa52889a318a1c318818c2),(223,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step79807 : Forces 14 118 12 [3,1,0,10,9,0,0,5,0,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step41675 : Forces 14 118 11 [3,1,0,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79803⟩, True.intro⟩, True.intro⟩, step79804⟩, step79805⟩, True.intro⟩, step79806⟩, step79807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41676 : Forces 14 118 11 [3,1,0,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x36d9a941524e610729134618828c2),(1177,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step41677 : Forces 14 118 11 [3,1,0,0,9,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step41678 : Forces 14 118 11 [3,1,0,0,9,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step41679 : Forces 14 118 11 [3,1,0,0,9,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 10000 [(172,p 0x1b35282a990629134618828c2),(173,p 0x1b31282a990628f2c518828c2),(517,p 0x17292826890628d2c518820c2),(172,p 0x17292826890628d24418818c2),(518,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22260 : Forces 14 118 10 [3,1,0,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step41673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41674⟩, step41675⟩, True.intro⟩, step41676⟩, step41677⟩, True.intro⟩, step41678⟩, step41679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41680 : Forces 14 118 11 [3,1,0,0,0,9,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41681 : Forces 14 118 11 [3,1,10,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x36a94941320e61e68841842082102),(1,p 0x2e99294111ce61a2108),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step79808 : Forces 14 118 12 [3,1,0,10,0,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79809 : Forces 14 118 12 [3,1,11,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step127913 : Forces 14 118 13 [3,1,0,10,11,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127914 : Forces 14 118 13 [3,1,12,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127915 : Forces 14 118 13 [3,1,0,10,11,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127916 : Forces 14 118 13 [3,1,0,10,11,9,0,5,12,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127917 : Forces 14 118 13 [3,1,0,10,11,9,0,5,0,12,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0x6cd4a0a92730839439c834618828c2),(869,p 0x2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step79810 : Forces 14 118 12 [3,1,0,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127915⟩, True.intro⟩, step127916⟩, step127917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79811 : Forces 14 118 12 [3,1,0,10,0,9,11,5,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b5ca4a04a4e252622314824418820c2),(1,p 0x5d325281a29481c318818c2)] ?_
  decide +kernel

theorem step127918 : Forces 14 118 13 [3,1,0,10,0,9,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127919 : Forces 14 118 13 [3,1,12,10,0,9,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127920 : Forces 14 118 13 [3,1,0,10,12,9,0,5,11,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127921 : Forces 14 118 13 [3,1,0,10,0,9,12,5,11,0,7,6,2] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step127922 : Forces 14 118 13 [3,1,0,10,0,9,0,5,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79812 : Forces 14 118 12 [3,1,0,10,0,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step127918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127919⟩, True.intro⟩, step127920⟩, True.intro⟩, step127921⟩, True.intro⟩, True.intro⟩, step127922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79813 : Forces 14 118 12 [3,1,0,10,0,9,0,5,0,11,7,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41682 : Forces 14 118 11 [3,1,0,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79809⟩, True.intro⟩, step79810⟩, True.intro⟩, step79811⟩, True.intro⟩, step79812⟩, step79813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41683 : Forces 14 118 11 [3,1,0,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x36d9a941524e610729134618828c2),(1177,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step41684 : Forces 14 118 11 [3,1,0,0,0,9,10,5,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step41685 : Forces 14 118 11 [3,1,0,0,0,9,0,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step41686 : Forces 14 118 11 [3,1,0,0,0,9,0,5,0,10,7,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22261 : Forces 14 118 10 [3,1,0,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step41680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41681⟩, step41682⟩, step41683⟩, True.intro⟩, step41684⟩, True.intro⟩, step41685⟩, step41686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22262 : Forces 14 118 10 [3,1,0,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940f2cb1c318818c2),(3334,p 0x5494a46962108)] ?_
  decide +kernel

theorem step22263 : Forces 14 118 10 [3,1,0,0,0,0,0,5,9,0,7,6,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd52462904d344d2c518828c2),(769,p 0x294a2269648e18c4),(770,p 0x294a1e69648e18c4),(1538,p 0x1e6962108)] ?_
  decide +kernel

theorem step22264 : Forces 14 118 10 [3,1,0,0,0,0,0,5,0,9,7,6,2] [] Required := by
  refine priced 10000 [(43,p 0x366a5065544f2c518828c2),(256,p 0x366a5055144d2c518828c2),(43,p 0x2e52504d13cd24418820c2),(1154,p 0x2a52504d13cd24418820c2),(42,p 0x2a52504d134b1c318818c2)] ?_
  decide +kernel

theorem step12039 : Forces 14 118 9 [3,1,0,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step22257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22258⟩, step22259⟩, step22260⟩, step22261⟩, step22262⟩, True.intro⟩, step22263⟩, step22264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5172 : Forces 14 118 8 [3,1,0,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step12039
  decide +kernel

theorem step2184 : Forces 14 118 7 [3,1,0,0,0,0,0,0,5,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6d9aa49755344f34518828c2),(2,p 0xdb6d94a4954d13cd24418820c2),(2,p 0x36d94a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2185 : Forces 14 118 7 [3,1,6,0,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(294,p 0x6db6cd524baa9a278c41862083102),(147,p 0x6db6cd524baa9a268c41852082902),(441,p 0x6db5cb524aa689e58841842082102),(147,p 0x6db5cb5249a679e58841842082102),(295,p 0x6db5ca5249a279a58841842082102),(294,p 0x1b5ca52889e6962108),(1176,p 0x6d7294a2279a294a)] ?_
  decide +kernel

theorem step2186 : Forces 14 118 7 [3,1,0,6,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(698,p 0x6db6cd524baa9a2394834518828c2),(116,p 0x6db6cd524baa99e39482c518820c2),(349,p 0x6db5ca5249a689a314824418820c2),(232,p 0x6cb5ac89e318c),(117,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step2187 : Forces 14 118 7 [3,1,0,0,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(395,p 0x6db6cd524baa992628f34618828c2),(131,p 0x6db6cd524baa992628f2c518828c2),(263,p 0x6db6cd524ba6990628d2c518828c2),(264,p 0x6db5ca5249a678e628b24418818c2),(263,p 0x6db5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step5173 : Forces 14 118 8 [3,1,0,0,0,6,0,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa49cc44f34518828c2),(2,p 0x6db6ca524aa641cc3cd24418820c2),(2,p 0x1b6ca5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5174 : Forces 14 118 8 [3,1,7,0,0,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(192,p 0x36db66a926d528e62678c41862083102),(96,p 0x36db66a926d528e62668c41862083102),(193,p 0x36db66a925d524e62268c41862083102),(192,p 0x36db66a925d324e61e68c41852082902),(192,p 0x36dae52924d11ce61a48841842082102),(289,p 0xdb652944d11ce61a2108),(1058,p 0xdae529444f1ce6162108)] ?_
  decide +kernel

theorem step5175 : Forces 14 118 8 [3,1,0,7,0,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x36db66a925d524e622394834518828c2),(64,p 0x36db65a9255324e61a314824418820c2),(64,p 0x36db25a924d324e61a314824418820c2),(193,p 0x36dae52924d324e61a314824418820c2),(64,p 0x36dae52924d320e61a314824418820c2),(449,p 0x325ad6)] ?_
  decide +kernel

theorem step5176 : Forces 14 118 8 [3,1,0,0,7,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x36db66a925d524e610728f34518828c2),(217,p 0x6db294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step5177 : Forces 14 118 8 [3,1,0,0,0,6,7,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(227,p 0x36db66a925ca41c520c4cf34618830c2),(228,p 0x36db66a925ca41c520c4cf34618828c2),(681,p 0x36db65a924c941c4a0c3cd24418820c2),(228,p 0x6db54a5244a103491c318818c2)] ?_
  decide +kernel

theorem step5178 : Forces 14 118 8 [3,1,0,0,0,6,0,7,5,0,0,0,2] [] Required := by
  refine priced 10001 [(67,p 0x36db66a9235482e51cc55134618830c2),(60,p 0x36db66a9235482a51cc4cf34618830c2),(329,p 0x36db66a9235482a49cc4cf34618830c2),(59,p 0x36db66a922d482a49cc4cf34618828c2),(127,p 0x36db65a9229482649cc3cd24418820c2),(247,p 0x36db65a9229482649cc34d24418820c2),(127,p 0x1b6d529492649cc34d24418820c2),(291,p 0x6db294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step5179 : Forces 14 118 8 [3,1,0,0,0,6,0,0,5,7,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x36d9ab50d5a4baa51cc44f34518828c2),(759,p 0x36d9ab50d5a4baa49cc44f34518828c2),(65,p 0x36d9ab50d5a4baa49cc3cd24418820c2),(44,p 0x36d9ab50d5a4ba239cc34924418820c2),(152,p 0x6cd5ac9a239cc3491c318818c2),(217,p 0x6cb5ac99e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5180 : Forces 14 118 8 [3,1,0,0,0,6,0,0,5,0,7,0,2] [] Required := by
  refine priced 10002 [(342,p 0x366b166cd524baa49cc4cf34618828c2),(171,p 0x366b166cd524ba649cc44f34618828c2),(598,p 0x366b166cb524aa649cc3cd24418820c2),(43,p 0x366b165ca52499e39cc3491c318818c2),(214,p 0xd9ac58a52899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step12040 : Forces 14 118 9 [3,1,0,0,0,6,0,0,5,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12041 : Forces 14 118 9 [3,1,8,0,0,6,0,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step12042 : Forces 14 118 9 [3,1,0,8,0,6,0,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(138,p 0xdb66a925d524e626414834618830c2),(345,p 0xdb66a925d324e622394834618828c2),(689,p 0xdb65a9255324e61e314824418820c2),(69,p 0xdae52924d320e61e314824418820c2),(69,p 0xb5ac4210)] ?_
  decide +kernel

theorem step12043 : Forces 14 118 9 [3,1,0,0,8,6,0,0,5,0,0,7,2] [] Required := by
  refine priced 10003 [(296,p 0xdb66a9265528e612728f34618830c2),(297,p 0xdb66a925d528e612728f34618830c2),(148,p 0xdb66a925d524e610728f34618830c2),(296,p 0xdae52924d11ce60e72891c318818c2),(74,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step41687 : Forces 14 118 11 [3,1,0,0,0,6,8,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step41688 : Forces 14 118 11 [3,1,10,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step41689 : Forces 14 118 11 [3,1,0,10,0,6,8,0,5,0,0,7,2] [] Required := by
  refine priced 10001 [(233,p 0x6db35492e520e250622394834618828c2),(232,p 0x6db31492a4a0e25061e39482c518820c2),(698,p 0x6db2d492a4a0e25061e394824418820c2),(232,p 0x6d72949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step41690 : Forces 14 118 11 [3,1,0,0,10,6,8,0,5,0,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x6db35492e520e290612828f34618830c2),(370,p 0x1b5ca52499083891c318818c2)] ?_
  decide +kernel

theorem step41691 : Forces 14 118 11 [3,1,0,0,0,6,8,10,5,0,0,7,2] [] Required := by
  refine priced 9999 [(148,p 0x6db354916a40a51c528c4cf34618830c2),(74,p 0x36d96a48a520528e44f24418820c2),(148,p 0x1b6cb524529044f24418820c2),(74,p 0x1b6cb524529044d24418820c2),(889,p 0x1b6ca52452903cd24418820c2),(371,p 0xdaa52923cb1c318818c2)] ?_
  decide +kernel

theorem step41692 : Forces 14 118 11 [3,1,0,0,0,6,8,0,5,10,0,7,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step79814 : Forces 14 118 12 [3,1,0,0,0,6,8,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step79815 : Forces 14 118 12 [3,1,11,0,0,6,8,0,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step79816 : Forces 14 118 12 [3,1,0,11,0,6,8,0,5,0,10,7,2] [] Required := by
  refine priced 10002 [(714,p 0x1b35492a4a0e25062239482c518820c2),(715,p 0x192d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step79817 : Forces 14 118 12 [3,1,0,0,11,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step79818 : Forces 14 118 12 [3,1,0,0,0,6,8,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step79819 : Forces 14 118 12 [3,1,0,0,0,6,8,0,5,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step41693 : Forces 14 118 11 [3,1,0,0,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step79814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79815⟩, step79816⟩, step79817⟩, True.intro⟩, True.intro⟩, step79818⟩, True.intro⟩, step79819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22265 : Forces 14 118 10 [3,1,0,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step41687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41688⟩, step41689⟩, step41690⟩, True.intro⟩, True.intro⟩, step41691⟩, True.intro⟩, step41692⟩, step41693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12044 : Forces 14 118 9 [3,1,0,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step22265
  decide +kernel

theorem step12045 : Forces 14 118 9 [3,1,0,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine priced 10000 [(138,p 0xdb66a9235482a51cc4d134618830c2),(330,p 0xdb66a9235482a49cc4cf34618830c2),(386,p 0xdb65a9229482649cc3cd24418820c2),(193,p 0xdae529229482641cc34d24418820c2),(303,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step12046 : Forces 14 118 9 [3,1,0,0,0,6,0,0,5,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a4caa51cc44f34518828c2),(1,p 0xd9ab50d5a4aaa49cc3cd2c518828c2),(1,p 0xe738529418c6)] ?_
  decide +kernel

theorem step41694 : Forces 14 118 11 [3,1,0,0,0,6,0,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41695 : Forces 14 118 11 [3,1,10,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9255324e61e68a41842082102),(1177,p 0xa94a4933c73986962106),(588,p 0xa94a4933c73986922106),(588,p 0x52944cf1ce61a2108),(588,p 0x52944cf1ce6162108)] ?_
  decide +kernel

theorem step79820 : Forces 14 118 12 [3,1,0,10,0,6,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79821 : Forces 14 118 12 [3,1,11,10,0,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79822 : Forces 14 118 12 [3,1,0,10,11,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79823 : Forces 14 118 12 [3,1,0,10,0,6,11,0,5,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step127923 : Forces 14 118 13 [3,1,0,10,0,6,0,11,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127924 : Forces 14 118 13 [3,1,12,10,0,6,0,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step127925 : Forces 14 118 13 [3,1,0,10,12,6,0,11,5,0,8,7,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step158264 : Forces 14 118 14 [3,1,0,10,0,6,12,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158265 : Forces 14 118 14 [3,1,13,10,0,6,12,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158266 : Forces 14 118 14 [3,1,0,10,13,6,12,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step158267 : Forces 14 118 14 [3,1,0,10,0,6,12,11,5,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step127926 : Forces 14 118 13 [3,1,0,10,0,6,12,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step158264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158265⟩, True.intro⟩, step158266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127927 : Forces 14 118 13 [3,1,0,10,0,6,0,11,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step79824 : Forces 14 118 12 [3,1,0,10,0,6,0,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step127923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127924⟩, True.intro⟩, step127925⟩, True.intro⟩, step127926⟩, True.intro⟩, True.intro⟩, step127927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79825 : Forces 14 118 12 [3,1,0,10,0,6,0,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step41696 : Forces 14 118 11 [3,1,0,10,0,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step79820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79821⟩, True.intro⟩, step79822⟩, True.intro⟩, step79823⟩, step79824⟩, True.intro⟩, step79825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41697 : Forces 14 118 11 [3,1,0,0,10,6,0,0,5,0,8,7,2] [] Required := by
  refine priced 10003 [(556,p 0x366a926d524e612728f34618830c2),(185,p 0x366a925d524e612728f34618830c2),(370,p 0x1529492678e73091c318818c2)] ?_
  decide +kernel

theorem step79826 : Forces 14 118 12 [3,1,0,0,0,6,10,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step79827 : Forces 14 118 12 [3,1,11,0,0,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79828 : Forces 14 118 12 [3,1,0,11,0,6,10,0,5,0,8,7,2] [] Required := by
  refine priced 10000 [(435,p 0x1b35492e520e250626394834618828c2),(869,p 0x1b2d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step79829 : Forces 14 118 12 [3,1,0,0,11,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79830 : Forces 14 118 12 [3,1,0,0,0,6,10,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step79831 : Forces 14 118 12 [3,1,0,0,0,6,10,0,5,11,8,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step41698 : Forces 14 118 11 [3,1,0,0,0,6,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step79826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79827⟩, step79828⟩, step79829⟩, True.intro⟩, True.intro⟩, step79830⟩, True.intro⟩, step79831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41699 : Forces 14 118 11 [3,1,0,0,0,6,0,10,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step41700 : Forces 14 118 11 [3,1,0,0,0,6,0,0,5,10,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step22266 : Forces 14 118 10 [3,1,0,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step41694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41695⟩, step41696⟩, step41697⟩, True.intro⟩, step41698⟩, step41699⟩, True.intro⟩, step41700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12047 : Forces 14 118 9 [3,1,0,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step22266
  decide +kernel

theorem step5181 : Forces 14 118 8 [3,1,0,0,0,6,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step12040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12041⟩, step12042⟩, step12043⟩, True.intro⟩, step12044⟩, step12045⟩, True.intro⟩, step12046⟩, step12047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2188 : Forces 14 118 7 [3,1,0,0,0,6,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step5173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5174⟩, step5175⟩, step5176⟩, True.intro⟩, step5177⟩, step5178⟩, True.intro⟩, step5179⟩, step5180⟩, step5181⟩, True.intro⟩
  decide +kernel

end Pure14L118
