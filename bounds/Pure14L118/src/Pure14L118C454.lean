import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32225 : Forces 14 118 11 [1,3,0,9,0,6,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step32226 : Forces 14 118 11 [1,3,10,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60186 : Forces 14 118 12 [1,3,0,9,10,6,0,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36daea92730839439c834518828c2),(2,p 0x1b5554c839839ca24418820c2),(2,p 0xaa69a239cc1c318818c2)] ?_
  decide +kernel

theorem step60187 : Forces 14 118 12 [1,3,11,9,10,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step60188 : Forces 14 118 12 [1,3,0,9,10,6,11,0,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c842018c6)] ?_
  decide +kernel

theorem step103710 : Forces 14 118 13 [1,3,0,9,10,6,0,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103711 : Forces 14 118 13 [1,3,12,9,10,6,0,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103712 : Forces 14 118 13 [1,3,0,9,10,6,12,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5024418820c2),(1666,p 0x2a4a52),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step166077 : Forces 14 118 15 [1,3,0,9,10,6,0,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166078 : Forces 14 118 15 [1,3,14,9,10,6,0,11,12,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step166079 : Forces 14 118 15 [1,3,0,9,10,6,14,11,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step185511 : Forces 14 118 18 [1,3,0,9,10,6,0,11,12,14,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step185512 : Forces 14 118 18 [1,3,17,9,10,6,0,11,12,14,8,5,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step185513 : Forces 14 118 18 [1,3,0,9,10,6,17,11,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step182430 : Forces 14 118 17 [1,3,0,9,10,6,0,11,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step185511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176471 : Forces 14 118 16 [1,3,0,9,10,6,0,11,12,14,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182430
  decide +kernel

theorem step166080 : Forces 14 118 15 [1,3,0,9,10,6,0,11,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176471
  decide +kernel

theorem step143861 : Forces 14 118 14 [1,3,0,9,10,6,0,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166079⟩, True.intro⟩, True.intro⟩, step166080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103713 : Forces 14 118 13 [1,3,0,9,10,6,0,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143861
  decide +kernel

theorem step103714 : Forces 14 118 13 [1,3,0,9,10,6,0,11,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step60189 : Forces 14 118 12 [1,3,0,9,10,6,0,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103712⟩, True.intro⟩, step103713⟩, step103714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103715 : Forces 14 118 13 [1,3,0,9,10,6,0,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103716 : Forces 14 118 13 [1,3,12,9,10,6,0,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103717 : Forces 14 118 13 [1,3,0,9,10,6,12,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step166081 : Forces 14 118 15 [1,3,0,9,10,6,0,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166082 : Forces 14 118 15 [1,3,14,9,10,6,0,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step185514 : Forces 14 118 18 [1,3,0,9,10,6,14,12,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185515 : Forces 14 118 18 [1,3,17,9,10,6,14,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step185516 : Forces 14 118 18 [1,3,0,9,10,6,14,12,11,17,8,5,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step182431 : Forces 14 118 17 [1,3,0,9,10,6,14,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176472 : Forces 14 118 16 [1,3,0,9,10,6,14,12,11,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182431
  decide +kernel

theorem step166083 : Forces 14 118 15 [1,3,0,9,10,6,14,12,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176472
  decide +kernel

theorem step166084 : Forces 14 118 15 [1,3,0,9,10,6,0,12,11,14,8,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step143862 : Forces 14 118 14 [1,3,0,9,10,6,0,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166083⟩, True.intro⟩, True.intro⟩, step166084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103718 : Forces 14 118 13 [1,3,0,9,10,6,0,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143862
  decide +kernel

theorem step103719 : Forces 14 118 13 [1,3,0,9,10,6,0,0,11,12,8,5,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step60190 : Forces 14 118 12 [1,3,0,9,10,6,0,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step103715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103717⟩, step103718⟩, True.intro⟩, step103719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60191 : Forces 14 118 12 [1,3,0,9,10,6,0,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32227 : Forces 14 118 11 [1,3,0,9,10,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step60186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60188⟩, step60189⟩, step60190⟩, step60191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60192 : Forces 14 118 12 [1,3,0,9,0,6,10,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60193 : Forces 14 118 12 [1,3,11,9,0,6,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step60194 : Forces 14 118 12 [1,3,0,9,11,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c842018c6)] ?_
  decide +kernel

theorem step103720 : Forces 14 118 13 [1,3,0,9,0,6,10,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103721 : Forces 14 118 13 [1,3,12,9,0,6,10,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103722 : Forces 14 118 13 [1,3,0,9,12,6,10,11,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step166085 : Forces 14 118 15 [1,3,0,9,0,6,10,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166086 : Forces 14 118 15 [1,3,14,9,0,6,10,11,12,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step166087 : Forces 14 118 15 [1,3,0,9,14,6,10,11,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166088 : Forces 14 118 15 [1,3,0,9,0,6,10,11,12,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143863 : Forces 14 118 14 [1,3,0,9,0,6,10,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166086⟩, True.intro⟩, step166087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103723 : Forces 14 118 13 [1,3,0,9,0,6,10,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143863
  decide +kernel

theorem step103724 : Forces 14 118 13 [1,3,0,9,0,6,10,11,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step60195 : Forces 14 118 12 [1,3,0,9,0,6,10,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103721⟩, True.intro⟩, step103722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103723⟩, step103724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103725 : Forces 14 118 13 [1,3,0,9,0,6,10,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103726 : Forces 14 118 13 [1,3,12,9,0,6,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166089 : Forces 14 118 15 [1,3,0,9,12,6,10,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166090 : Forces 14 118 15 [1,3,14,9,12,6,10,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step185517 : Forces 14 118 18 [1,3,0,9,12,6,10,14,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185518 : Forces 14 118 18 [1,3,17,9,12,6,10,14,11,0,8,5,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step185519 : Forces 14 118 18 [1,3,0,9,12,6,10,14,11,17,8,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step182432 : Forces 14 118 17 [1,3,0,9,12,6,10,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176473 : Forces 14 118 16 [1,3,0,9,12,6,10,14,11,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step182432
  decide +kernel

theorem step166091 : Forces 14 118 15 [1,3,0,9,12,6,10,14,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176473
  decide +kernel

theorem step166092 : Forces 14 118 15 [1,3,0,9,12,6,10,0,11,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step143864 : Forces 14 118 14 [1,3,0,9,12,6,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166091⟩, True.intro⟩, step166092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103727 : Forces 14 118 13 [1,3,0,9,12,6,10,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143864
  decide +kernel

theorem step166093 : Forces 14 118 15 [1,3,0,9,0,6,10,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166094 : Forces 14 118 15 [1,3,14,9,0,6,10,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step166095 : Forces 14 118 15 [1,3,0,9,14,6,10,12,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166096 : Forces 14 118 15 [1,3,0,9,0,6,10,12,11,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step143865 : Forces 14 118 14 [1,3,0,9,0,6,10,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166094⟩, True.intro⟩, step166095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103728 : Forces 14 118 13 [1,3,0,9,0,6,10,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143865
  decide +kernel

theorem step103729 : Forces 14 118 13 [1,3,0,9,0,6,10,0,11,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60196 : Forces 14 118 12 [1,3,0,9,0,6,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step103725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103726⟩, True.intro⟩, step103727⟩, True.intro⟩, True.intro⟩, step103728⟩, True.intro⟩, step103729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60197 : Forces 14 118 12 [1,3,0,9,0,6,10,0,0,11,8,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step32228 : Forces 14 118 11 [1,3,0,9,0,6,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step60192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60193⟩, True.intro⟩, step60194⟩, True.intro⟩, True.intro⟩, step60195⟩, step60196⟩, step60197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60198 : Forces 14 118 12 [1,3,0,9,0,6,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step60199 : Forces 14 118 12 [1,3,11,9,0,6,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103730 : Forces 14 118 13 [1,3,0,9,11,6,0,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103731 : Forces 14 118 13 [1,3,12,9,11,6,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166097 : Forces 14 118 15 [1,3,0,9,11,6,12,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166098 : Forces 14 118 15 [1,3,14,9,11,6,12,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step182433 : Forces 14 118 17 [1,3,0,9,11,6,12,10,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182434 : Forces 14 118 17 [1,3,16,9,11,6,12,10,14,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 36 ?_
  decide +kernel

theorem step182435 : Forces 14 118 17 [1,3,0,9,11,6,12,10,14,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step176474 : Forces 14 118 16 [1,3,0,9,11,6,12,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166099 : Forces 14 118 15 [1,3,0,9,11,6,12,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176474
  decide +kernel

theorem step166100 : Forces 14 118 15 [1,3,0,9,11,6,12,10,0,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143866 : Forces 14 118 14 [1,3,0,9,11,6,12,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166099⟩, step166100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103732 : Forces 14 118 13 [1,3,0,9,11,6,12,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143866
  decide +kernel

theorem step166101 : Forces 14 118 15 [1,3,0,9,11,6,0,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166102 : Forces 14 118 15 [1,3,14,9,11,6,0,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step166103 : Forces 14 118 15 [1,3,0,9,11,6,14,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step166104 : Forces 14 118 15 [1,3,0,9,11,6,0,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step143867 : Forces 14 118 14 [1,3,0,9,11,6,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166103⟩, True.intro⟩, True.intro⟩, step166104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103733 : Forces 14 118 13 [1,3,0,9,11,6,0,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143867
  decide +kernel

theorem step103734 : Forces 14 118 13 [1,3,0,9,11,6,0,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step60200 : Forces 14 118 12 [1,3,0,9,11,6,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103732⟩, True.intro⟩, step103733⟩, step103734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103735 : Forces 14 118 13 [1,3,0,9,0,6,11,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103736 : Forces 14 118 13 [1,3,12,9,0,6,11,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103737 : Forces 14 118 13 [1,3,0,9,12,6,11,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step166105 : Forces 14 118 15 [1,3,0,9,0,6,11,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166106 : Forces 14 118 15 [1,3,14,9,0,6,11,10,12,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step182436 : Forces 14 118 17 [1,3,0,9,14,6,11,10,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182437 : Forces 14 118 17 [1,3,16,9,14,6,11,10,12,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182438 : Forces 14 118 17 [1,3,0,9,14,6,11,10,12,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176475 : Forces 14 118 16 [1,3,0,9,14,6,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166107 : Forces 14 118 15 [1,3,0,9,14,6,11,10,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176475
  decide +kernel

theorem step166108 : Forces 14 118 15 [1,3,0,9,0,6,11,10,12,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143868 : Forces 14 118 14 [1,3,0,9,0,6,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166106⟩, True.intro⟩, step166107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103738 : Forces 14 118 13 [1,3,0,9,0,6,11,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143868
  decide +kernel

theorem step103739 : Forces 14 118 13 [1,3,0,9,0,6,11,10,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step60201 : Forces 14 118 12 [1,3,0,9,0,6,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103736⟩, True.intro⟩, step103737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103738⟩, step103739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103740 : Forces 14 118 13 [1,3,0,9,0,6,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103741 : Forces 14 118 13 [1,3,12,9,0,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103742 : Forces 14 118 13 [1,3,0,9,12,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step166109 : Forces 14 118 15 [1,3,0,9,0,6,12,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166110 : Forces 14 118 15 [1,3,14,9,0,6,12,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step182439 : Forces 14 118 17 [1,3,0,9,14,6,12,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182440 : Forces 14 118 17 [1,3,16,9,14,6,12,10,11,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182441 : Forces 14 118 17 [1,3,0,9,14,6,12,10,11,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176476 : Forces 14 118 16 [1,3,0,9,14,6,12,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166111 : Forces 14 118 15 [1,3,0,9,14,6,12,10,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176476
  decide +kernel

theorem step166112 : Forces 14 118 15 [1,3,0,9,0,6,12,10,11,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step143869 : Forces 14 118 14 [1,3,0,9,0,6,12,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166110⟩, True.intro⟩, step166111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103743 : Forces 14 118 13 [1,3,0,9,0,6,12,10,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143869
  decide +kernel

theorem step103744 : Forces 14 118 13 [1,3,0,9,0,6,0,10,11,12,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step60202 : Forces 14 118 12 [1,3,0,9,0,6,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step103740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103741⟩, True.intro⟩, step103742⟩, True.intro⟩, step103743⟩, True.intro⟩, True.intro⟩, step103744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60203 : Forces 14 118 12 [1,3,0,9,0,6,0,10,0,11,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step32229 : Forces 14 118 11 [1,3,0,9,0,6,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step60198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60199⟩, True.intro⟩, step60200⟩, True.intro⟩, step60201⟩, True.intro⟩, step60202⟩, step60203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60204 : Forces 14 118 12 [1,3,0,9,0,6,0,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step60205 : Forces 14 118 12 [1,3,11,9,0,6,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103745 : Forces 14 118 13 [1,3,0,9,11,6,0,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103746 : Forces 14 118 13 [1,3,12,9,11,6,0,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166113 : Forces 14 118 15 [1,3,0,9,11,6,12,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166114 : Forces 14 118 15 [1,3,14,9,11,6,12,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166115 : Forces 14 118 15 [1,3,0,9,11,6,12,14,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step166116 : Forces 14 118 15 [1,3,0,9,11,6,12,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143870 : Forces 14 118 14 [1,3,0,9,11,6,12,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166115⟩, True.intro⟩, step166116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103747 : Forces 14 118 13 [1,3,0,9,11,6,12,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143870
  decide +kernel

theorem step166117 : Forces 14 118 15 [1,3,0,9,11,6,0,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166118 : Forces 14 118 15 [1,3,14,9,11,6,0,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step166119 : Forces 14 118 15 [1,3,0,9,11,6,14,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step166120 : Forces 14 118 15 [1,3,0,9,11,6,0,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step143871 : Forces 14 118 14 [1,3,0,9,11,6,0,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166119⟩, True.intro⟩, True.intro⟩, step166120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103748 : Forces 14 118 13 [1,3,0,9,11,6,0,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143871
  decide +kernel

theorem step103749 : Forces 14 118 13 [1,3,0,9,11,6,0,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step60206 : Forces 14 118 12 [1,3,0,9,11,6,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step103745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103747⟩, step103748⟩, True.intro⟩, step103749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103750 : Forces 14 118 13 [1,3,0,9,0,6,11,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103751 : Forces 14 118 13 [1,3,12,9,0,6,11,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166121 : Forces 14 118 15 [1,3,0,9,12,6,11,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166122 : Forces 14 118 15 [1,3,14,9,12,6,11,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182442 : Forces 14 118 17 [1,3,0,9,12,6,11,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182443 : Forces 14 118 17 [1,3,16,9,12,6,11,14,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step182444 : Forces 14 118 17 [1,3,0,9,12,6,11,14,10,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176477 : Forces 14 118 16 [1,3,0,9,12,6,11,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166123 : Forces 14 118 15 [1,3,0,9,12,6,11,14,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176477
  decide +kernel

theorem step166124 : Forces 14 118 15 [1,3,0,9,12,6,11,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143872 : Forces 14 118 14 [1,3,0,9,12,6,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166123⟩, True.intro⟩, step166124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103752 : Forces 14 118 13 [1,3,0,9,12,6,11,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143872
  decide +kernel

theorem step166125 : Forces 14 118 15 [1,3,0,9,0,6,11,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166126 : Forces 14 118 15 [1,3,14,9,0,6,11,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step166127 : Forces 14 118 15 [1,3,0,9,14,6,11,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step166128 : Forces 14 118 15 [1,3,0,9,0,6,11,12,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step143873 : Forces 14 118 14 [1,3,0,9,0,6,11,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166126⟩, True.intro⟩, step166127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103753 : Forces 14 118 13 [1,3,0,9,0,6,11,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143873
  decide +kernel

theorem step103754 : Forces 14 118 13 [1,3,0,9,0,6,11,0,10,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60207 : Forces 14 118 12 [1,3,0,9,0,6,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step103750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103751⟩, True.intro⟩, step103752⟩, True.intro⟩, True.intro⟩, step103753⟩, True.intro⟩, step103754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103755 : Forces 14 118 13 [1,3,0,9,0,6,0,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103756 : Forces 14 118 13 [1,3,12,9,0,6,0,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103757 : Forces 14 118 13 [1,3,0,9,12,6,0,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step166129 : Forces 14 118 15 [1,3,0,9,0,6,12,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166130 : Forces 14 118 15 [1,3,14,9,0,6,12,11,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step166131 : Forces 14 118 15 [1,3,0,9,14,6,12,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step166132 : Forces 14 118 15 [1,3,0,9,0,6,12,11,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step143874 : Forces 14 118 14 [1,3,0,9,0,6,12,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166130⟩, True.intro⟩, step166131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103758 : Forces 14 118 13 [1,3,0,9,0,6,12,11,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143874
  decide +kernel

theorem step103759 : Forces 14 118 13 [1,3,0,9,0,6,0,11,10,12,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step60208 : Forces 14 118 12 [1,3,0,9,0,6,0,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step103755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103756⟩, True.intro⟩, step103757⟩, True.intro⟩, step103758⟩, True.intro⟩, True.intro⟩, step103759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60209 : Forces 14 118 12 [1,3,0,9,0,6,0,0,10,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32230 : Forces 14 118 11 [1,3,0,9,0,6,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step60204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60205⟩, True.intro⟩, step60206⟩, True.intro⟩, step60207⟩, step60208⟩, True.intro⟩, step60209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32231 : Forces 14 118 11 [1,3,0,9,0,6,0,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17418 : Forces 14 118 10 [1,3,0,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32226⟩, True.intro⟩, step32227⟩, True.intro⟩, step32228⟩, step32229⟩, step32230⟩, step32231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17419 : Forces 14 118 10 [1,3,0,0,9,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step17420 : Forces 14 118 10 [1,3,0,0,0,6,9,0,0,0,8,5,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step32232 : Forces 14 118 11 [1,3,0,0,0,6,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step32233 : Forces 14 118 11 [1,3,10,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60210 : Forces 14 118 12 [1,3,0,10,0,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step60211 : Forces 14 118 12 [1,3,11,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103760 : Forces 14 118 13 [1,3,0,10,11,6,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103761 : Forces 14 118 13 [1,3,12,10,11,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103762 : Forces 14 118 13 [1,3,0,10,11,6,12,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step103763 : Forces 14 118 13 [1,3,0,10,11,6,0,9,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103764 : Forces 14 118 13 [1,3,0,10,11,6,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step60212 : Forces 14 118 12 [1,3,0,10,11,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103762⟩, True.intro⟩, step103763⟩, step103764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103765 : Forces 14 118 13 [1,3,0,10,0,6,11,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103766 : Forces 14 118 13 [1,3,12,10,0,6,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166133 : Forces 14 118 15 [1,3,0,10,12,6,11,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166134 : Forces 14 118 15 [1,3,14,10,12,6,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182445 : Forces 14 118 17 [1,3,0,10,12,6,11,9,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182446 : Forces 14 118 17 [1,3,16,10,12,6,11,9,14,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182447 : Forces 14 118 17 [1,3,0,10,12,6,11,9,14,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step176478 : Forces 14 118 16 [1,3,0,10,12,6,11,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166135 : Forces 14 118 15 [1,3,0,10,12,6,11,9,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176478
  decide +kernel

theorem step166136 : Forces 14 118 15 [1,3,0,10,12,6,11,9,0,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143875 : Forces 14 118 14 [1,3,0,10,12,6,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166135⟩, step166136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103767 : Forces 14 118 13 [1,3,0,10,12,6,11,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143875
  decide +kernel

theorem step166137 : Forces 14 118 15 [1,3,0,10,0,6,11,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166138 : Forces 14 118 15 [1,3,14,10,0,6,11,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step166139 : Forces 14 118 15 [1,3,0,10,14,6,11,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step166140 : Forces 14 118 15 [1,3,0,10,0,6,11,9,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step143876 : Forces 14 118 14 [1,3,0,10,0,6,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166138⟩, True.intro⟩, step166139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103768 : Forces 14 118 13 [1,3,0,10,0,6,11,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143876
  decide +kernel

theorem step103769 : Forces 14 118 13 [1,3,0,10,0,6,11,9,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step60213 : Forces 14 118 12 [1,3,0,10,0,6,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103766⟩, True.intro⟩, step103767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103768⟩, step103769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103770 : Forces 14 118 13 [1,3,0,10,0,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103771 : Forces 14 118 13 [1,3,12,10,0,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166141 : Forces 14 118 15 [1,3,0,10,12,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166142 : Forces 14 118 15 [1,3,14,10,12,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step166143 : Forces 14 118 15 [1,3,0,10,12,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166144 : Forces 14 118 15 [1,3,0,10,12,6,0,9,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step143877 : Forces 14 118 14 [1,3,0,10,12,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166143⟩, True.intro⟩, True.intro⟩, step166144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103772 : Forces 14 118 13 [1,3,0,10,12,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143877
  decide +kernel

theorem step166145 : Forces 14 118 15 [1,3,0,10,0,6,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166146 : Forces 14 118 15 [1,3,14,10,0,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step166147 : Forces 14 118 15 [1,3,0,10,14,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step166148 : Forces 14 118 15 [1,3,0,10,0,6,12,9,11,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143878 : Forces 14 118 14 [1,3,0,10,0,6,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166146⟩, True.intro⟩, step166147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103773 : Forces 14 118 13 [1,3,0,10,0,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143878
  decide +kernel

theorem step103774 : Forces 14 118 13 [1,3,0,10,0,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step60214 : Forces 14 118 12 [1,3,0,10,0,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step103770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103771⟩, True.intro⟩, step103772⟩, True.intro⟩, step103773⟩, True.intro⟩, True.intro⟩, step103774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60215 : Forces 14 118 12 [1,3,0,10,0,6,0,9,0,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xb94941120e61e314824418820c2),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step32234 : Forces 14 118 11 [1,3,0,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step60210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60211⟩, True.intro⟩, step60212⟩, True.intro⟩, step60213⟩, True.intro⟩, step60214⟩, step60215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60216 : Forces 14 118 12 [1,3,0,0,10,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step60217 : Forces 14 118 12 [1,3,11,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103775 : Forces 14 118 13 [1,3,0,11,10,6,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103776 : Forces 14 118 13 [1,3,12,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103777 : Forces 14 118 13 [1,3,0,11,10,6,12,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step103778 : Forces 14 118 13 [1,3,0,11,10,6,0,9,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103779 : Forces 14 118 13 [1,3,0,11,10,6,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step60218 : Forces 14 118 12 [1,3,0,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103777⟩, True.intro⟩, step103778⟩, step103779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60219 : Forces 14 118 12 [1,3,0,0,10,6,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x2e992940b1c318818c2),(1666,p 0xa9294891c318818c2),(5000,p 0x5494a42108)] ?_
  decide +kernel

theorem step103780 : Forces 14 118 13 [1,3,0,0,10,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step103781 : Forces 14 118 13 [1,3,12,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166149 : Forces 14 118 15 [1,3,0,12,10,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166150 : Forces 14 118 15 [1,3,14,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step166151 : Forces 14 118 15 [1,3,0,12,10,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166152 : Forces 14 118 15 [1,3,0,12,10,6,0,9,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step143879 : Forces 14 118 14 [1,3,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166151⟩, True.intro⟩, True.intro⟩, step166152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103782 : Forces 14 118 13 [1,3,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143879
  decide +kernel

theorem step166153 : Forces 14 118 15 [1,3,0,0,10,6,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166154 : Forces 14 118 15 [1,3,14,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step185520 : Forces 14 118 18 [1,3,0,14,10,6,12,9,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185521 : Forces 14 118 18 [1,3,17,14,10,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185522 : Forces 14 118 18 [1,3,0,14,10,6,12,9,11,17,8,5,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step182448 : Forces 14 118 17 [1,3,0,14,10,6,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176479 : Forces 14 118 16 [1,3,0,14,10,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182448
  decide +kernel

theorem step166155 : Forces 14 118 15 [1,3,0,14,10,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176479
  decide +kernel

theorem step166156 : Forces 14 118 15 [1,3,0,0,10,6,12,9,11,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143880 : Forces 14 118 14 [1,3,0,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166154⟩, step166155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103783 : Forces 14 118 13 [1,3,0,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143880
  decide +kernel

theorem step103784 : Forces 14 118 13 [1,3,0,0,10,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step60220 : Forces 14 118 12 [1,3,0,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step103780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103781⟩, step103782⟩, True.intro⟩, True.intro⟩, step103783⟩, True.intro⟩, True.intro⟩, step103784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60221 : Forces 14 118 12 [1,3,0,0,10,6,0,9,0,11,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730d1c318818c2)] ?_
  decide +kernel

theorem step32235 : Forces 14 118 11 [1,3,0,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step60216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60217⟩, step60218⟩, True.intro⟩, True.intro⟩, step60219⟩, True.intro⟩, step60220⟩, step60221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60222 : Forces 14 118 12 [1,3,0,0,0,6,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c44f34518828c2),(2,p 0x1b54a4a04a4e3cd24418820c2),(2,p 0xaa64a503491c318818c2)] ?_
  decide +kernel

theorem step60223 : Forces 14 118 12 [1,3,11,0,0,6,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103785 : Forces 14 118 13 [1,3,0,11,0,6,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103786 : Forces 14 118 13 [1,3,12,11,0,6,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step103787 : Forces 14 118 13 [1,3,0,11,12,6,10,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step166157 : Forces 14 118 15 [1,3,0,11,0,6,10,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166158 : Forces 14 118 15 [1,3,14,11,0,6,10,9,12,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step166159 : Forces 14 118 15 [1,3,0,11,14,6,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166160 : Forces 14 118 15 [1,3,0,11,0,6,10,9,12,14,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step143881 : Forces 14 118 14 [1,3,0,11,0,6,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166158⟩, True.intro⟩, step166159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103788 : Forces 14 118 13 [1,3,0,11,0,6,10,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143881
  decide +kernel

theorem step103789 : Forces 14 118 13 [1,3,0,11,0,6,10,9,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step60224 : Forces 14 118 12 [1,3,0,11,0,6,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step103785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103786⟩, True.intro⟩, step103787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103788⟩, step103789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60225 : Forces 14 118 12 [1,3,0,0,11,6,10,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x2e992940b1c318818c2),(1666,p 0xa9294891c318818c2),(5000,p 0x5494a42108)] ?_
  decide +kernel

theorem step103790 : Forces 14 118 13 [1,3,0,0,0,6,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step103791 : Forces 14 118 13 [1,3,12,0,0,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166161 : Forces 14 118 15 [1,3,0,12,0,6,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166162 : Forces 14 118 15 [1,3,14,12,0,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step166163 : Forces 14 118 15 [1,3,0,12,14,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step166164 : Forces 14 118 15 [1,3,0,12,0,6,10,9,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step143882 : Forces 14 118 14 [1,3,0,12,0,6,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166162⟩, True.intro⟩, step166163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103792 : Forces 14 118 13 [1,3,0,12,0,6,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143882
  decide +kernel

theorem step103793 : Forces 14 118 13 [1,3,0,0,12,6,10,9,11,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x16a50b1c318818c2),(3334,p 0xa5282108)] ?_
  decide +kernel

theorem step103794 : Forces 14 118 13 [1,3,0,0,0,6,10,9,11,12,8,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step60226 : Forces 14 118 12 [1,3,0,0,0,6,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step103790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103791⟩, step103792⟩, step103793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60227 : Forces 14 118 12 [1,3,0,0,0,6,10,9,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step32236 : Forces 14 118 11 [1,3,0,0,0,6,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step60222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60223⟩, step60224⟩, step60225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60226⟩, step60227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60228 : Forces 14 118 12 [1,3,0,0,0,6,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step60229 : Forces 14 118 12 [1,3,11,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103795 : Forces 14 118 13 [1,3,0,11,0,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103796 : Forces 14 118 13 [1,3,12,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166165 : Forces 14 118 15 [1,3,0,11,12,6,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166166 : Forces 14 118 15 [1,3,14,11,12,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step166167 : Forces 14 118 15 [1,3,0,11,12,6,14,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step166168 : Forces 14 118 15 [1,3,0,11,12,6,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step143883 : Forces 14 118 14 [1,3,0,11,12,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166167⟩, True.intro⟩, True.intro⟩, step166168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103797 : Forces 14 118 13 [1,3,0,11,12,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143883
  decide +kernel

theorem step166169 : Forces 14 118 15 [1,3,0,11,0,6,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166170 : Forces 14 118 15 [1,3,14,11,0,6,12,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166171 : Forces 14 118 15 [1,3,0,11,14,6,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166172 : Forces 14 118 15 [1,3,0,11,0,6,12,9,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143884 : Forces 14 118 14 [1,3,0,11,0,6,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166170⟩, True.intro⟩, step166171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103798 : Forces 14 118 13 [1,3,0,11,0,6,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143884
  decide +kernel

theorem step103799 : Forces 14 118 13 [1,3,0,11,0,6,0,9,10,12,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step60230 : Forces 14 118 12 [1,3,0,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step103795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103796⟩, True.intro⟩, step103797⟩, True.intro⟩, step103798⟩, True.intro⟩, True.intro⟩, step103799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103800 : Forces 14 118 13 [1,3,0,0,11,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step103801 : Forces 14 118 13 [1,3,12,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166173 : Forces 14 118 15 [1,3,0,12,11,6,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166174 : Forces 14 118 15 [1,3,14,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step166175 : Forces 14 118 15 [1,3,0,12,11,6,14,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step166176 : Forces 14 118 15 [1,3,0,12,11,6,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step143885 : Forces 14 118 14 [1,3,0,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166175⟩, True.intro⟩, True.intro⟩, step166176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103802 : Forces 14 118 13 [1,3,0,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143885
  decide +kernel

theorem step166177 : Forces 14 118 15 [1,3,0,0,11,6,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166178 : Forces 14 118 15 [1,3,14,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166179 : Forces 14 118 15 [1,3,0,14,11,6,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166180 : Forces 14 118 15 [1,3,0,0,11,6,12,9,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143886 : Forces 14 118 14 [1,3,0,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166178⟩, step166179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103803 : Forces 14 118 13 [1,3,0,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143886
  decide +kernel

theorem step103804 : Forces 14 118 13 [1,3,0,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step60231 : Forces 14 118 12 [1,3,0,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step103800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103801⟩, step103802⟩, True.intro⟩, True.intro⟩, step103803⟩, True.intro⟩, True.intro⟩, step103804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103805 : Forces 14 118 13 [1,3,0,0,0,6,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step103806 : Forces 14 118 13 [1,3,12,0,0,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166181 : Forces 14 118 15 [1,3,0,12,0,6,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166182 : Forces 14 118 15 [1,3,14,12,0,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step166183 : Forces 14 118 15 [1,3,0,12,14,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step166184 : Forces 14 118 15 [1,3,0,12,0,6,11,9,10,14,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step143887 : Forces 14 118 14 [1,3,0,12,0,6,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166182⟩, True.intro⟩, step166183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103807 : Forces 14 118 13 [1,3,0,12,0,6,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143887
  decide +kernel

theorem step103808 : Forces 14 118 13 [1,3,0,0,12,6,11,9,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step103809 : Forces 14 118 13 [1,3,0,0,0,6,11,9,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step60232 : Forces 14 118 12 [1,3,0,0,0,6,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step103805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103806⟩, step103807⟩, step103808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60233 : Forces 14 118 12 [1,3,0,0,0,6,0,9,10,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32237 : Forces 14 118 11 [1,3,0,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step60228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60229⟩, step60230⟩, step60231⟩, True.intro⟩, step60232⟩, True.intro⟩, True.intro⟩, step60233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32238 : Forces 14 118 11 [1,3,0,0,0,6,0,9,0,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step17421 : Forces 14 118 10 [1,3,0,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32233⟩, step32234⟩, step32235⟩, True.intro⟩, step32236⟩, True.intro⟩, step32237⟩, step32238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
