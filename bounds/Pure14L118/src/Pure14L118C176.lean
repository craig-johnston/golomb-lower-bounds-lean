import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26978 : Forces 14 118 11 [1,3,0,5,0,7,0,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step26979 : Forces 14 118 11 [1,3,10,5,0,7,0,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26980 : Forces 14 118 11 [1,3,0,5,10,7,0,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step26981 : Forces 14 118 11 [1,3,0,5,0,7,10,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step49774 : Forces 14 118 12 [1,3,0,5,0,7,0,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49775 : Forces 14 118 12 [1,3,11,5,0,7,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step87980 : Forces 14 118 13 [1,3,0,5,11,7,0,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step87981 : Forces 14 118 13 [1,3,12,5,11,7,0,10,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step133439 : Forces 14 118 14 [1,3,0,5,11,7,12,10,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step133440 : Forces 14 118 14 [1,3,13,5,11,7,12,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133441 : Forces 14 118 14 [1,3,0,5,11,7,12,10,13,0,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step133442 : Forces 14 118 14 [1,3,0,5,11,7,12,10,0,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step87982 : Forces 14 118 13 [1,3,0,5,11,7,12,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step133439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133441⟩, step133442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87983 : Forces 14 118 13 [1,3,0,5,11,7,0,10,12,0,9,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step87984 : Forces 14 118 13 [1,3,0,5,11,7,0,10,0,12,9,6,2] [] Required := by
  refine priced 12 [(1,p 0x6cc4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step49776 : Forces 14 118 12 [1,3,0,5,11,7,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step87980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87982⟩, True.intro⟩, step87983⟩, step87984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87985 : Forces 14 118 13 [1,3,0,5,0,7,11,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87986 : Forces 14 118 13 [1,3,12,5,0,7,11,10,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87987 : Forces 14 118 13 [1,3,0,5,12,7,11,10,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133443 : Forces 14 118 14 [1,3,0,5,0,7,11,10,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133444 : Forces 14 118 14 [1,3,13,5,0,7,11,10,12,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133445 : Forces 14 118 14 [1,3,0,5,13,7,11,10,12,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133446 : Forces 14 118 14 [1,3,0,5,0,7,11,10,12,13,9,6,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step87988 : Forces 14 118 13 [1,3,0,5,0,7,11,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step133443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133444⟩, True.intro⟩, step133445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87989 : Forces 14 118 13 [1,3,0,5,0,7,11,10,0,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step49777 : Forces 14 118 12 [1,3,0,5,0,7,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step87985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87986⟩, True.intro⟩, step87987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87988⟩, step87989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87990 : Forces 14 118 13 [1,3,0,5,0,7,0,10,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87991 : Forces 14 118 13 [1,3,12,5,0,7,0,10,11,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87992 : Forces 14 118 13 [1,3,0,5,12,7,0,10,11,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133447 : Forces 14 118 14 [1,3,0,5,0,7,12,10,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133448 : Forces 14 118 14 [1,3,13,5,0,7,12,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160875 : Forces 14 118 15 [1,3,0,5,13,7,12,10,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160876 : Forces 14 118 15 [1,3,14,5,13,7,12,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160877 : Forces 14 118 15 [1,3,0,5,13,7,12,10,11,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step133449 : Forces 14 118 14 [1,3,0,5,13,7,12,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step160875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133450 : Forces 14 118 14 [1,3,0,5,0,7,12,10,11,13,9,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step87993 : Forces 14 118 13 [1,3,0,5,0,7,12,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step133447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133448⟩, True.intro⟩, step133449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87994 : Forces 14 118 13 [1,3,0,5,0,7,0,10,11,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49778 : Forces 14 118 12 [1,3,0,5,0,7,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step87990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87991⟩, True.intro⟩, step87992⟩, True.intro⟩, step87993⟩, True.intro⟩, True.intro⟩, step87994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87995 : Forces 14 118 13 [1,3,0,5,0,7,0,10,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step87996 : Forces 14 118 13 [1,3,12,5,0,7,0,10,0,11,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87997 : Forces 14 118 13 [1,3,0,5,12,7,0,10,0,11,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step87998 : Forces 14 118 13 [1,3,0,5,0,7,12,10,0,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step87999 : Forces 14 118 13 [1,3,0,5,0,7,0,10,12,11,9,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49779 : Forces 14 118 12 [1,3,0,5,0,7,0,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step87995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87996⟩, True.intro⟩, step87997⟩, True.intro⟩, step87998⟩, True.intro⟩, step87999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26982 : Forces 14 118 11 [1,3,0,5,0,7,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step49774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49775⟩, True.intro⟩, step49776⟩, True.intro⟩, step49777⟩, True.intro⟩, step49778⟩, step49779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49780 : Forces 14 118 12 [1,3,0,5,0,7,0,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49781 : Forces 14 118 12 [1,3,11,5,0,7,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88000 : Forces 14 118 13 [1,3,0,5,11,7,0,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step88001 : Forces 14 118 13 [1,3,12,5,11,7,0,0,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step133451 : Forces 14 118 14 [1,3,0,5,11,7,12,0,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step133452 : Forces 14 118 14 [1,3,13,5,11,7,12,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133453 : Forces 14 118 14 [1,3,0,5,11,7,12,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step133454 : Forces 14 118 14 [1,3,0,5,11,7,12,0,10,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step88002 : Forces 14 118 13 [1,3,0,5,11,7,12,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133453⟩, True.intro⟩, step133454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88003 : Forces 14 118 13 [1,3,0,5,11,7,0,12,10,0,9,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88004 : Forces 14 118 13 [1,3,0,5,11,7,0,0,10,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step49782 : Forces 14 118 12 [1,3,0,5,11,7,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step88000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88002⟩, step88003⟩, True.intro⟩, step88004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88005 : Forces 14 118 13 [1,3,0,5,0,7,11,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88006 : Forces 14 118 13 [1,3,12,5,0,7,11,0,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88007 : Forces 14 118 13 [1,3,0,5,12,7,11,0,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133455 : Forces 14 118 14 [1,3,0,5,0,7,11,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133456 : Forces 14 118 14 [1,3,13,5,0,7,11,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133457 : Forces 14 118 14 [1,3,0,5,13,7,11,12,10,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133458 : Forces 14 118 14 [1,3,0,5,0,7,11,12,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step88008 : Forces 14 118 13 [1,3,0,5,0,7,11,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133456⟩, True.intro⟩, step133457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88009 : Forces 14 118 13 [1,3,0,5,0,7,11,0,10,12,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49783 : Forces 14 118 12 [1,3,0,5,0,7,11,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step88005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88006⟩, True.intro⟩, step88007⟩, True.intro⟩, True.intro⟩, step88008⟩, True.intro⟩, step88009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88010 : Forces 14 118 13 [1,3,0,5,0,7,0,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88011 : Forces 14 118 13 [1,3,12,5,0,7,0,11,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88012 : Forces 14 118 13 [1,3,0,5,12,7,0,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133459 : Forces 14 118 14 [1,3,0,5,0,7,12,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133460 : Forces 14 118 14 [1,3,13,5,0,7,12,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160878 : Forces 14 118 15 [1,3,0,5,13,7,12,11,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160879 : Forces 14 118 15 [1,3,14,5,13,7,12,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160880 : Forces 14 118 15 [1,3,0,5,13,7,12,11,10,14,9,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step133461 : Forces 14 118 14 [1,3,0,5,13,7,12,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step160878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133462 : Forces 14 118 14 [1,3,0,5,0,7,12,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step88013 : Forces 14 118 13 [1,3,0,5,0,7,12,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133460⟩, True.intro⟩, step133461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88014 : Forces 14 118 13 [1,3,0,5,0,7,0,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49784 : Forces 14 118 12 [1,3,0,5,0,7,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step88010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88011⟩, True.intro⟩, step88012⟩, True.intro⟩, step88013⟩, True.intro⟩, True.intro⟩, step88014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49785 : Forces 14 118 12 [1,3,0,5,0,7,0,0,10,11,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step26983 : Forces 14 118 11 [1,3,0,5,0,7,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step49780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49781⟩, True.intro⟩, step49782⟩, True.intro⟩, step49783⟩, step49784⟩, True.intro⟩, step49785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26984 : Forces 14 118 11 [1,3,0,5,0,7,0,0,0,10,9,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14081 : Forces 14 118 10 [1,3,0,5,0,7,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step26978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26979⟩, True.intro⟩, step26980⟩, True.intro⟩, step26981⟩, step26982⟩, step26983⟩, step26984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14082 : Forces 14 118 10 [1,3,0,5,0,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14083 : Forces 14 118 10 [1,3,9,5,0,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdb6aaa4a0e44d18a40a51852882942),(1,p 0x1b5554c841c7962948)] ?_
  decide +kernel

theorem step14084 : Forces 14 118 10 [1,3,0,5,9,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0xdb6dae520e4c831441882c518828c2),(371,p 0xdb6daa4a0e4c831439882c518828c2),(370,p 0xdb6baa4a0e44831439882c518828c2),(370,p 0x2d6b264210)] ?_
  decide +kernel

theorem step26985 : Forces 14 118 11 [1,3,0,5,0,9,7,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26986 : Forces 14 118 11 [1,3,10,5,0,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 3333 [(111,p 0x6db6d529071283111ca40e51872883942),(778,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step26987 : Forces 14 118 11 [1,3,0,5,10,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db6d52907128308414420834518828c2)] ?_
  decide +kernel

theorem step49786 : Forces 14 118 12 [1,3,0,5,0,9,7,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49787 : Forces 14 118 12 [1,3,11,5,0,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49788 : Forces 14 118 12 [1,3,0,5,11,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step88015 : Forces 14 118 13 [1,3,0,5,0,9,7,10,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88016 : Forces 14 118 13 [1,3,12,5,0,9,7,10,11,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step88017 : Forces 14 118 13 [1,3,0,5,12,9,7,10,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step133463 : Forces 14 118 14 [1,3,0,5,0,9,7,10,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133464 : Forces 14 118 14 [1,3,13,5,0,9,7,10,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133465 : Forces 14 118 14 [1,3,0,5,13,9,7,10,11,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133466 : Forces 14 118 14 [1,3,0,5,0,9,7,10,11,12,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step88018 : Forces 14 118 13 [1,3,0,5,0,9,7,10,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step133463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133464⟩, True.intro⟩, step133465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133467 : Forces 14 118 14 [1,3,0,5,0,9,7,10,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133468 : Forces 14 118 14 [1,3,13,5,0,9,7,10,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133469 : Forces 14 118 14 [1,3,0,5,13,9,7,10,11,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133470 : Forces 14 118 14 [1,3,0,5,0,9,7,10,11,13,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step88019 : Forces 14 118 13 [1,3,0,5,0,9,7,10,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step133467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133468⟩, True.intro⟩, step133469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49789 : Forces 14 118 12 [1,3,0,5,0,9,7,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step88015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88016⟩, True.intro⟩, step88017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88018⟩, step88019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88020 : Forces 14 118 13 [1,3,0,5,0,9,7,10,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88021 : Forces 14 118 13 [1,3,12,5,0,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88022 : Forces 14 118 13 [1,3,0,5,12,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133471 : Forces 14 118 14 [1,3,0,5,0,9,7,10,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133472 : Forces 14 118 14 [1,3,13,5,0,9,7,10,12,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step133473 : Forces 14 118 14 [1,3,0,5,13,9,7,10,12,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step133474 : Forces 14 118 14 [1,3,0,5,0,9,7,10,12,11,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step88023 : Forces 14 118 13 [1,3,0,5,0,9,7,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step133471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133472⟩, True.intro⟩, step133473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88024 : Forces 14 118 13 [1,3,0,5,0,9,7,10,0,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step49790 : Forces 14 118 12 [1,3,0,5,0,9,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step88020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88021⟩, True.intro⟩, step88022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88023⟩, True.intro⟩, step88024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49791 : Forces 14 118 12 [1,3,0,5,0,9,7,10,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step26988 : Forces 14 118 11 [1,3,0,5,0,9,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49787⟩, True.intro⟩, step49788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49789⟩, step49790⟩, step49791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49792 : Forces 14 118 12 [1,3,0,5,0,9,7,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49793 : Forces 14 118 12 [1,3,11,5,0,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49794 : Forces 14 118 12 [1,3,0,5,11,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step88025 : Forces 14 118 13 [1,3,0,5,0,9,7,11,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88026 : Forces 14 118 13 [1,3,12,5,0,9,7,11,10,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step88027 : Forces 14 118 13 [1,3,0,5,12,9,7,11,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step133475 : Forces 14 118 14 [1,3,0,5,0,9,7,11,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133476 : Forces 14 118 14 [1,3,13,5,0,9,7,11,10,12,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133477 : Forces 14 118 14 [1,3,0,5,13,9,7,11,10,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step133478 : Forces 14 118 14 [1,3,0,5,0,9,7,11,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step88028 : Forces 14 118 13 [1,3,0,5,0,9,7,11,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step133475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133476⟩, True.intro⟩, step133477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88029 : Forces 14 118 13 [1,3,0,5,0,9,7,11,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49795 : Forces 14 118 12 [1,3,0,5,0,9,7,11,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step88025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88026⟩, True.intro⟩, step88027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88028⟩, step88029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88030 : Forces 14 118 13 [1,3,0,5,0,9,7,0,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88031 : Forces 14 118 13 [1,3,12,5,0,9,7,0,10,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88032 : Forces 14 118 13 [1,3,0,5,12,9,7,0,10,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step133479 : Forces 14 118 14 [1,3,0,5,0,9,7,12,10,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133480 : Forces 14 118 14 [1,3,13,5,0,9,7,12,10,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133481 : Forces 14 118 14 [1,3,0,5,13,9,7,12,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step133482 : Forces 14 118 14 [1,3,0,5,0,9,7,12,10,11,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88033 : Forces 14 118 13 [1,3,0,5,0,9,7,12,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step133479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133480⟩, True.intro⟩, step133481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88034 : Forces 14 118 13 [1,3,0,5,0,9,7,0,10,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49796 : Forces 14 118 12 [1,3,0,5,0,9,7,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step88030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88031⟩, True.intro⟩, step88032⟩, True.intro⟩, True.intro⟩, step88033⟩, True.intro⟩, True.intro⟩, step88034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88035 : Forces 14 118 13 [1,3,0,5,0,9,7,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88036 : Forces 14 118 13 [1,3,12,5,0,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88037 : Forces 14 118 13 [1,3,0,5,12,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88038 : Forces 14 118 13 [1,3,0,5,0,9,7,12,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step88039 : Forces 14 118 13 [1,3,0,5,0,9,7,0,10,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49797 : Forces 14 118 12 [1,3,0,5,0,9,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step88035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88036⟩, True.intro⟩, step88037⟩, True.intro⟩, True.intro⟩, step88038⟩, True.intro⟩, step88039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26989 : Forces 14 118 11 [1,3,0,5,0,9,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49793⟩, True.intro⟩, step49794⟩, True.intro⟩, True.intro⟩, step49795⟩, True.intro⟩, step49796⟩, step49797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49798 : Forces 14 118 12 [1,3,0,5,0,9,7,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49799 : Forces 14 118 12 [1,3,11,5,0,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49800 : Forces 14 118 12 [1,3,0,5,11,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step88040 : Forces 14 118 13 [1,3,0,5,0,9,7,11,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88041 : Forces 14 118 13 [1,3,12,5,0,9,7,11,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step88042 : Forces 14 118 13 [1,3,0,5,12,9,7,11,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step133483 : Forces 14 118 14 [1,3,0,5,0,9,7,11,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133484 : Forces 14 118 14 [1,3,13,5,0,9,7,11,12,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133485 : Forces 14 118 14 [1,3,0,5,13,9,7,11,12,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step133486 : Forces 14 118 14 [1,3,0,5,0,9,7,11,12,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step88043 : Forces 14 118 13 [1,3,0,5,0,9,7,11,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step133483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133484⟩, True.intro⟩, step133485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88044 : Forces 14 118 13 [1,3,0,5,0,9,7,11,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49801 : Forces 14 118 12 [1,3,0,5,0,9,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step88040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88041⟩, True.intro⟩, step88042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88043⟩, True.intro⟩, step88044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88045 : Forces 14 118 13 [1,3,0,5,0,9,7,0,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88046 : Forces 14 118 13 [1,3,12,5,0,9,7,0,11,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88047 : Forces 14 118 13 [1,3,0,5,12,9,7,0,11,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step133487 : Forces 14 118 14 [1,3,0,5,0,9,7,12,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133488 : Forces 14 118 14 [1,3,13,5,0,9,7,12,11,10,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133489 : Forces 14 118 14 [1,3,0,5,13,9,7,12,11,10,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0xd9ab50d5a46ad03c618830c2),(214,p 0x6cd5a86ad234518828c2),(171,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step133490 : Forces 14 118 14 [1,3,0,5,0,9,7,12,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88048 : Forces 14 118 13 [1,3,0,5,0,9,7,12,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step133487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133488⟩, True.intro⟩, step133489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88049 : Forces 14 118 13 [1,3,0,5,0,9,7,0,11,10,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49802 : Forces 14 118 12 [1,3,0,5,0,9,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step88045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88046⟩, True.intro⟩, step88047⟩, True.intro⟩, True.intro⟩, step88048⟩, True.intro⟩, True.intro⟩, step88049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49803 : Forces 14 118 12 [1,3,0,5,0,9,7,0,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step26990 : Forces 14 118 11 [1,3,0,5,0,9,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step49798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49799⟩, True.intro⟩, step49800⟩, True.intro⟩, True.intro⟩, step49801⟩, step49802⟩, True.intro⟩, step49803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26991 : Forces 14 118 11 [1,3,0,5,0,9,7,0,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step14085 : Forces 14 118 10 [1,3,0,5,0,9,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step26985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26986⟩, True.intro⟩, step26987⟩, True.intro⟩, True.intro⟩, step26988⟩, step26989⟩, step26990⟩, step26991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26992 : Forces 14 118 11 [1,3,0,5,0,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step26993 : Forces 14 118 11 [1,3,10,5,0,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(488,p 0x6db54a4a0524e4cf18a40a51852882942),(162,p 0x6db54a4a04a4e44f18a40a51852882942),(570,p 0xdb6a94940949c89e3148),(162,p 0xdb6a94940949c89a2948),(325,p 0xdaaa94940949c89a2948),(244,p 0x6d54c94a06962948)] ?_
  decide +kernel

theorem step49804 : Forces 14 118 12 [1,3,0,5,10,0,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step49805 : Forces 14 118 12 [1,3,11,5,10,0,7,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49806 : Forces 14 118 12 [1,3,0,5,10,11,7,9,0,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x1b6db2d281493894984a4a34618830c2),(1,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step49807 : Forces 14 118 12 [1,3,0,5,10,0,7,9,11,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48b520528e4c831439882c518828c2),(741,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step49808 : Forces 14 118 12 [1,3,0,5,10,0,7,9,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88050 : Forces 14 118 13 [1,3,0,5,10,0,7,9,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step88051 : Forces 14 118 13 [1,3,12,5,10,0,7,9,0,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88052 : Forces 14 118 13 [1,3,0,5,10,12,7,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step133491 : Forces 14 118 14 [1,3,0,5,10,0,7,9,12,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133492 : Forces 14 118 14 [1,3,13,5,10,0,7,9,12,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133493 : Forces 14 118 14 [1,3,0,5,10,13,7,9,12,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step133494 : Forces 14 118 14 [1,3,0,5,10,0,7,9,12,13,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x4c831439882c518828c2),(385,p 0x44831439882c518820c2)] ?_
  decide +kernel

theorem step88053 : Forces 14 118 13 [1,3,0,5,10,0,7,9,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step133491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133492⟩, True.intro⟩, True.intro⟩, step133493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88054 : Forces 14 118 13 [1,3,0,5,10,0,7,9,0,12,11,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49809 : Forces 14 118 12 [1,3,0,5,10,0,7,9,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step88050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88051⟩, True.intro⟩, True.intro⟩, step88052⟩, True.intro⟩, True.intro⟩, step88053⟩, step88054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26994 : Forces 14 118 11 [1,3,0,5,10,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49805⟩, True.intro⟩, True.intro⟩, step49806⟩, True.intro⟩, True.intro⟩, step49807⟩, step49808⟩, step49809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49810 : Forces 14 118 12 [1,3,0,5,0,10,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49811 : Forces 14 118 12 [1,3,11,5,0,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49812 : Forces 14 118 12 [1,3,0,5,11,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step88055 : Forces 14 118 13 [1,3,0,5,0,10,7,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88056 : Forces 14 118 13 [1,3,12,5,0,10,7,9,11,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step88057 : Forces 14 118 13 [1,3,0,5,12,10,7,9,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step133495 : Forces 14 118 14 [1,3,0,5,0,10,7,9,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133496 : Forces 14 118 14 [1,3,13,5,0,10,7,9,11,12,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step133497 : Forces 14 118 14 [1,3,0,5,13,10,7,9,11,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step133498 : Forces 14 118 14 [1,3,0,5,0,10,7,9,11,12,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step88058 : Forces 14 118 13 [1,3,0,5,0,10,7,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step133495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133496⟩, True.intro⟩, step133497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88059 : Forces 14 118 13 [1,3,0,5,0,10,7,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49813 : Forces 14 118 12 [1,3,0,5,0,10,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step88055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88056⟩, True.intro⟩, step88057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88058⟩, step88059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88060 : Forces 14 118 13 [1,3,0,5,0,10,7,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88061 : Forces 14 118 13 [1,3,12,5,0,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88062 : Forces 14 118 13 [1,3,0,5,12,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133499 : Forces 14 118 14 [1,3,0,5,0,10,7,9,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133500 : Forces 14 118 14 [1,3,13,5,0,10,7,9,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133501 : Forces 14 118 14 [1,3,0,5,13,10,7,9,12,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step133502 : Forces 14 118 14 [1,3,0,5,0,10,7,9,12,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step88063 : Forces 14 118 13 [1,3,0,5,0,10,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step133499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133500⟩, True.intro⟩, step133501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133503 : Forces 14 118 14 [1,3,0,5,0,10,7,9,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step133504 : Forces 14 118 14 [1,3,13,5,0,10,7,9,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133505 : Forces 14 118 14 [1,3,0,5,13,10,7,9,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133506 : Forces 14 118 14 [1,3,0,5,0,10,7,9,13,11,12,6,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step88064 : Forces 14 118 13 [1,3,0,5,0,10,7,9,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step133503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133504⟩, True.intro⟩, step133505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49814 : Forces 14 118 12 [1,3,0,5,0,10,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step88060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88061⟩, True.intro⟩, step88062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88063⟩, True.intro⟩, step88064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49815 : Forces 14 118 12 [1,3,0,5,0,10,7,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step26995 : Forces 14 118 11 [1,3,0,5,0,10,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49811⟩, True.intro⟩, step49812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49813⟩, step49814⟩, step49815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49816 : Forces 14 118 12 [1,3,0,5,0,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49817 : Forces 14 118 12 [1,3,11,5,0,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step49818 : Forces 14 118 12 [1,3,0,5,11,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step88065 : Forces 14 118 13 [1,3,0,5,0,11,7,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88066 : Forces 14 118 13 [1,3,12,5,0,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88067 : Forces 14 118 13 [1,3,0,5,12,11,7,9,10,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x36d9aa48b520528e34518828c2),(172,p 0x1b6cb52452902c518828c2)] ?_
  decide +kernel

theorem step133507 : Forces 14 118 14 [1,3,0,5,0,11,7,9,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133508 : Forces 14 118 14 [1,3,13,5,0,11,7,9,10,12,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133509 : Forces 14 118 14 [1,3,0,5,13,11,7,9,10,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133510 : Forces 14 118 14 [1,3,0,5,0,11,7,9,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step88068 : Forces 14 118 13 [1,3,0,5,0,11,7,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step133507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133508⟩, True.intro⟩, step133509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88069 : Forces 14 118 13 [1,3,0,5,0,11,7,9,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49819 : Forces 14 118 12 [1,3,0,5,0,11,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step88065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88066⟩, True.intro⟩, step88067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88068⟩, step88069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88070 : Forces 14 118 13 [1,3,0,5,0,0,7,9,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88071 : Forces 14 118 13 [1,3,12,5,0,0,7,9,10,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88072 : Forces 14 118 13 [1,3,0,5,12,0,7,9,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88073 : Forces 14 118 13 [1,3,0,5,0,12,7,9,10,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step88074 : Forces 14 118 13 [1,3,0,5,0,0,7,9,10,11,12,6,2] [] Required := by
  refine priced 10001 [(417,p 0x9a2414834518828c2),(416,p 0x99e39482c418820c2),(417,p 0x89a31482c418820c2)] ?_
  decide +kernel

theorem step49820 : Forces 14 118 12 [1,3,0,5,0,0,7,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step88070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88071⟩, True.intro⟩, step88072⟩, step88073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49821 : Forces 14 118 12 [1,3,0,5,0,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step26996 : Forces 14 118 11 [1,3,0,5,0,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49817⟩, True.intro⟩, step49818⟩, step49819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49820⟩, step49821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49822 : Forces 14 118 12 [1,3,0,5,0,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49823 : Forces 14 118 12 [1,3,11,5,0,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49824 : Forces 14 118 12 [1,3,0,5,11,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step88075 : Forces 14 118 13 [1,3,0,5,0,11,7,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88076 : Forces 14 118 13 [1,3,12,5,0,11,7,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88077 : Forces 14 118 13 [1,3,0,5,12,11,7,9,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step133511 : Forces 14 118 14 [1,3,0,5,0,11,7,9,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133512 : Forces 14 118 14 [1,3,13,5,0,11,7,9,12,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133513 : Forces 14 118 14 [1,3,0,5,13,11,7,9,12,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133514 : Forces 14 118 14 [1,3,0,5,0,11,7,9,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step88078 : Forces 14 118 13 [1,3,0,5,0,11,7,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step133511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133512⟩, True.intro⟩, step133513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88079 : Forces 14 118 13 [1,3,0,5,0,11,7,9,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49825 : Forces 14 118 12 [1,3,0,5,0,11,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step88075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88076⟩, True.intro⟩, step88077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88078⟩, True.intro⟩, step88079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88080 : Forces 14 118 13 [1,3,0,5,0,0,7,9,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88081 : Forces 14 118 13 [1,3,12,5,0,0,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88082 : Forces 14 118 13 [1,3,0,5,12,0,7,9,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step133515 : Forces 14 118 14 [1,3,0,5,0,12,7,9,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133516 : Forces 14 118 14 [1,3,13,5,0,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133517 : Forces 14 118 14 [1,3,0,5,13,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step133518 : Forces 14 118 14 [1,3,0,5,0,12,7,9,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88083 : Forces 14 118 13 [1,3,0,5,0,12,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step133515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133516⟩, True.intro⟩, step133517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88084 : Forces 14 118 13 [1,3,0,5,0,0,7,9,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49826 : Forces 14 118 12 [1,3,0,5,0,0,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step88080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88081⟩, True.intro⟩, step88082⟩, step88083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88085 : Forces 14 118 13 [1,3,0,5,0,0,7,9,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step88086 : Forces 14 118 13 [1,3,12,5,0,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88087 : Forces 14 118 13 [1,3,0,5,12,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88088 : Forces 14 118 13 [1,3,0,5,0,12,7,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step88089 : Forces 14 118 13 [1,3,0,5,0,0,7,9,12,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49827 : Forces 14 118 12 [1,3,0,5,0,0,7,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step88085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88086⟩, True.intro⟩, step88087⟩, step88088⟩, True.intro⟩, True.intro⟩, step88089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26997 : Forces 14 118 11 [1,3,0,5,0,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step49822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49823⟩, True.intro⟩, step49824⟩, step49825⟩, True.intro⟩, True.intro⟩, step49826⟩, True.intro⟩, step49827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26998 : Forces 14 118 11 [1,3,0,5,0,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step14086 : Forces 14 118 10 [1,3,0,5,0,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step26992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26993⟩, True.intro⟩, step26994⟩, step26995⟩, True.intro⟩, True.intro⟩, step26996⟩, step26997⟩, step26998⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
