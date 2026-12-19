import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42145 : Forces 13 101 9 [1,0,0,4,0,6,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step148914 : Forces 13 101 11 [1,8,0,4,0,6,0,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226989 : Forces 13 101 12 [1,8,10,4,0,6,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step226990 : Forces 13 101 12 [1,8,10,4,11,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step320134 : Forces 13 101 13 [1,8,10,4,0,6,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320135 : Forces 13 101 13 [1,8,10,4,12,6,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step320136 : Forces 13 101 13 [1,8,10,4,0,6,11,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step320137 : Forces 13 101 13 [1,8,10,4,0,6,11,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226991 : Forces 13 101 12 [1,8,10,4,0,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320135⟩, True.intro⟩, True.intro⟩, step320136⟩, True.intro⟩, step320137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226992 : Forces 13 101 12 [1,8,10,4,0,6,0,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step226993 : Forces 13 101 12 [1,8,10,4,0,6,0,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148915 : Forces 13 101 11 [1,8,10,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step226989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226990⟩, True.intro⟩, step226991⟩, step226992⟩, True.intro⟩, step226993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226994 : Forces 13 101 12 [1,8,0,4,10,6,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226995 : Forces 13 101 12 [1,8,11,4,10,6,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step320138 : Forces 13 101 13 [1,8,0,4,10,6,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320139 : Forces 13 101 13 [1,8,12,4,10,6,11,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step388559 : Forces 13 101 14 [1,8,0,4,10,6,11,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388560 : Forces 13 101 14 [1,8,13,4,10,6,11,12,7,0,3,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step388561 : Forces 13 101 14 [1,8,0,4,10,6,11,12,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step320140 : Forces 13 101 13 [1,8,0,4,10,6,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step388559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320141 : Forces 13 101 13 [1,8,0,4,10,6,11,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226996 : Forces 13 101 12 [1,8,0,4,10,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320140⟩, True.intro⟩, step320141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320142 : Forces 13 101 13 [1,8,0,4,10,6,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320143 : Forces 13 101 13 [1,8,12,4,10,6,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step320144 : Forces 13 101 13 [1,8,0,4,10,6,12,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step388562 : Forces 13 101 14 [1,8,0,4,10,6,0,11,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step388563 : Forces 13 101 14 [1,8,13,4,10,6,0,11,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388564 : Forces 13 101 14 [1,8,0,4,10,6,13,11,7,12,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step320145 : Forces 13 101 13 [1,8,0,4,10,6,0,11,7,12,3,2] [] Required := by
  refine splitGap ?_ step388562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226997 : Forces 13 101 12 [1,8,0,4,10,6,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step320142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320144⟩, True.intro⟩, True.intro⟩, step320145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226998 : Forces 13 101 12 [1,8,0,4,10,6,0,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148916 : Forces 13 101 11 [1,8,0,4,10,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step226994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226996⟩, step226997⟩, True.intro⟩, step226998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226999 : Forces 13 101 12 [1,8,0,4,0,6,10,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320146 : Forces 13 101 13 [1,8,11,4,0,6,10,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320147 : Forces 13 101 13 [1,8,11,4,12,6,10,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step320148 : Forces 13 101 13 [1,8,11,4,0,6,10,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step320149 : Forces 13 101 13 [1,8,11,4,0,6,10,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227000 : Forces 13 101 12 [1,8,11,4,0,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320147⟩, True.intro⟩, True.intro⟩, step320148⟩, True.intro⟩, step320149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320150 : Forces 13 101 13 [1,8,0,4,11,6,10,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320151 : Forces 13 101 13 [1,8,12,4,11,6,10,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step388565 : Forces 13 101 14 [1,8,0,4,11,6,10,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388566 : Forces 13 101 14 [1,8,13,4,11,6,10,12,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step388567 : Forces 13 101 14 [1,8,0,4,11,6,10,12,7,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step320152 : Forces 13 101 13 [1,8,0,4,11,6,10,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step388565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320153 : Forces 13 101 13 [1,8,0,4,11,6,10,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step227001 : Forces 13 101 12 [1,8,0,4,11,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320152⟩, True.intro⟩, step320153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320154 : Forces 13 101 13 [1,8,0,4,0,6,10,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320155 : Forces 13 101 13 [1,8,12,4,0,6,10,11,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step320156 : Forces 13 101 13 [1,8,0,4,12,6,10,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320157 : Forces 13 101 13 [1,8,0,4,0,6,10,11,7,12,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227002 : Forces 13 101 12 [1,8,0,4,0,6,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step320154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320155⟩, True.intro⟩, step320156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227003 : Forces 13 101 12 [1,8,0,4,0,6,10,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148917 : Forces 13 101 11 [1,8,0,4,0,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step226999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227000⟩, True.intro⟩, step227001⟩, True.intro⟩, True.intro⟩, step227002⟩, True.intro⟩, step227003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227004 : Forces 13 101 12 [1,8,0,4,0,6,0,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320158 : Forces 13 101 13 [1,8,11,4,0,6,0,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320159 : Forces 13 101 13 [1,8,11,4,12,6,0,10,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step388568 : Forces 13 101 14 [1,8,11,4,0,6,12,10,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388569 : Forces 13 101 14 [1,8,11,4,13,6,12,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step388570 : Forces 13 101 14 [1,8,11,4,0,6,12,10,7,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step320160 : Forces 13 101 13 [1,8,11,4,0,6,12,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step388568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320161 : Forces 13 101 13 [1,8,11,4,0,6,0,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227005 : Forces 13 101 12 [1,8,11,4,0,6,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step320158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320159⟩, True.intro⟩, step320160⟩, True.intro⟩, True.intro⟩, step320161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227006 : Forces 13 101 12 [1,8,0,4,11,6,0,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step227007 : Forces 13 101 12 [1,8,0,4,0,6,11,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step227008 : Forces 13 101 12 [1,8,0,4,0,6,0,10,7,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step148918 : Forces 13 101 11 [1,8,0,4,0,6,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step227004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227005⟩, True.intro⟩, step227006⟩, True.intro⟩, step227007⟩, True.intro⟩, True.intro⟩, step227008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227009 : Forces 13 101 12 [1,8,0,4,0,6,0,0,7,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227010 : Forces 13 101 12 [1,8,11,4,0,6,0,0,7,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227011 : Forces 13 101 12 [1,8,0,4,11,6,0,0,7,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step227012 : Forces 13 101 12 [1,8,0,4,0,6,11,0,7,10,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step227013 : Forces 13 101 12 [1,8,0,4,0,6,0,11,7,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step148919 : Forces 13 101 11 [1,8,0,4,0,6,0,0,7,10,3,2] [] Required := by
  refine splitGap ?_ step227009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227010⟩, True.intro⟩, step227011⟩, True.intro⟩, step227012⟩, step227013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87134 : Forces 13 101 10 [1,8,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step148914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148915⟩, True.intro⟩, step148916⟩, True.intro⟩, step148917⟩, step148918⟩, True.intro⟩, step148919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42146 : Forces 13 101 9 [1,8,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87134
  decide +kernel

theorem step87135 : Forces 13 101 10 [1,0,8,4,0,6,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step87136 : Forces 13 101 10 [1,9,8,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x1931492a992730f1ca40c51852882942),(3,p 0x64c5249a641cc3462902946),(2,p 0x2239ce),(1,p 0x4210)] ?_
  decide +kernel

theorem step87137 : Forces 13 101 10 [1,0,8,4,9,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step87138 : Forces 13 101 10 [1,0,8,4,0,6,9,0,7,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step87139 : Forces 13 101 10 [1,0,8,4,0,6,0,9,7,0,3,2] [] Required := by
  refine priced 10001 [(278,p 0x19314918a41324e61e394818a3162882),(833,p 0x19314914a41324e61e314818a3122082),(278,p 0xc98a49320e61a314814a3122082),(555,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step87140 : Forces 13 101 10 [1,0,8,4,0,6,0,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42147 : Forces 13 101 9 [1,0,8,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87136⟩, True.intro⟩, True.intro⟩, step87137⟩, True.intro⟩, step87138⟩, step87139⟩, True.intro⟩, step87140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87141 : Forces 13 101 10 [1,0,0,4,8,6,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step227014 : Forces 13 101 12 [1,9,0,4,8,6,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227015 : Forces 13 101 12 [1,9,11,4,8,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step388571 : Forces 13 101 14 [1,9,0,4,8,6,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388572 : Forces 13 101 14 [1,9,13,4,8,6,11,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388573 : Forces 13 101 14 [1,9,0,4,8,6,11,13,7,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step388574 : Forces 13 101 14 [1,9,0,4,8,6,11,0,7,13,3,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step320162 : Forces 13 101 13 [1,9,0,4,8,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step388571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388573⟩, True.intro⟩, step388574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227016 : Forces 13 101 12 [1,9,0,4,8,6,11,0,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step320162
  decide +kernel

theorem step227017 : Forces 13 101 12 [1,9,0,4,8,6,0,11,7,0,3,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step227018 : Forces 13 101 12 [1,9,0,4,8,6,0,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step148920 : Forces 13 101 11 [1,9,0,4,8,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227016⟩, step227017⟩, True.intro⟩, step227018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87142 : Forces 13 101 10 [1,9,0,4,8,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148920
  decide +kernel

theorem step87143 : Forces 13 101 10 [1,0,9,4,8,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step87144 : Forces 13 101 10 [1,0,0,4,8,6,9,0,7,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step87145 : Forces 13 101 10 [1,0,0,4,8,6,0,9,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step87146 : Forces 13 101 10 [1,0,0,4,8,6,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step42148 : Forces 13 101 9 [1,0,0,4,8,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87142⟩, step87143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87144⟩, step87145⟩, True.intro⟩, step87146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87147 : Forces 13 101 10 [1,0,0,4,0,6,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step227019 : Forces 13 101 12 [1,9,0,4,0,6,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320163 : Forces 13 101 13 [1,9,11,4,0,6,8,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320164 : Forces 13 101 13 [1,9,11,4,12,6,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step320165 : Forces 13 101 13 [1,9,11,4,0,6,8,12,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step320166 : Forces 13 101 13 [1,9,11,4,0,6,8,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227020 : Forces 13 101 12 [1,9,11,4,0,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320164⟩, True.intro⟩, True.intro⟩, step320165⟩, True.intro⟩, step320166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320167 : Forces 13 101 13 [1,9,0,4,11,6,8,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320168 : Forces 13 101 13 [1,9,12,4,11,6,8,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step320169 : Forces 13 101 13 [1,9,0,4,11,6,8,12,7,0,3,2] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c628c3c618830c2),(256,p 0x64c52462903c618830c2)] ?_
  decide +kernel

theorem step320170 : Forces 13 101 13 [1,9,0,4,11,6,8,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step227021 : Forces 13 101 12 [1,9,0,4,11,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320169⟩, True.intro⟩, step320170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320171 : Forces 13 101 13 [1,9,0,4,0,6,8,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320172 : Forces 13 101 13 [1,9,12,4,0,6,8,11,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step320173 : Forces 13 101 13 [1,9,0,4,12,6,8,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320174 : Forces 13 101 13 [1,9,0,4,0,6,8,11,7,12,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step227022 : Forces 13 101 12 [1,9,0,4,0,6,8,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step320171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320172⟩, True.intro⟩, step320173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227023 : Forces 13 101 12 [1,9,0,4,0,6,8,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step148921 : Forces 13 101 11 [1,9,0,4,0,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227020⟩, True.intro⟩, step227021⟩, True.intro⟩, True.intro⟩, step227022⟩, True.intro⟩, step227023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87148 : Forces 13 101 10 [1,9,0,4,0,6,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148921
  decide +kernel

theorem step87149 : Forces 13 101 10 [1,0,9,4,0,6,8,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87150 : Forces 13 101 10 [1,0,0,4,9,6,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step148922 : Forces 13 101 11 [1,0,0,4,0,6,8,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320175 : Forces 13 101 13 [1,10,0,4,0,6,8,9,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320176 : Forces 13 101 13 [1,10,12,4,0,6,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320177 : Forces 13 101 13 [1,10,0,4,12,6,8,9,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320178 : Forces 13 101 13 [1,10,0,4,0,6,8,9,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227024 : Forces 13 101 12 [1,10,0,4,0,6,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step320175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320176⟩, True.intro⟩, step320177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148923 : Forces 13 101 11 [1,10,0,4,0,6,8,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227024
  decide +kernel

theorem step148924 : Forces 13 101 11 [1,0,10,4,0,6,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step148925 : Forces 13 101 11 [1,0,0,4,10,6,8,9,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step148926 : Forces 13 101 11 [1,0,0,4,0,6,8,9,7,10,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step87151 : Forces 13 101 10 [1,0,0,4,0,6,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step148922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148923⟩, step148924⟩, True.intro⟩, step148925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87152 : Forces 13 101 10 [1,0,0,4,0,6,8,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42149 : Forces 13 101 9 [1,0,0,4,0,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87148⟩, step87149⟩, True.intro⟩, step87150⟩, True.intro⟩, True.intro⟩, step87151⟩, True.intro⟩, step87152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87153 : Forces 13 101 10 [1,0,0,4,0,6,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step227025 : Forces 13 101 12 [1,9,0,4,0,6,0,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227026 : Forces 13 101 12 [1,9,11,4,0,6,0,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227027 : Forces 13 101 12 [1,9,0,4,11,6,0,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320179 : Forces 13 101 13 [1,9,0,4,0,6,11,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320180 : Forces 13 101 13 [1,9,12,4,0,6,11,8,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step320181 : Forces 13 101 13 [1,9,0,4,12,6,11,8,7,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x64c524629034518828c2),(370,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step320182 : Forces 13 101 13 [1,9,0,4,0,6,11,8,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227028 : Forces 13 101 12 [1,9,0,4,0,6,11,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step320179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320180⟩, True.intro⟩, step320181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227029 : Forces 13 101 12 [1,9,0,4,0,6,0,8,7,11,3,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step148927 : Forces 13 101 11 [1,9,0,4,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step227025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227026⟩, True.intro⟩, step227027⟩, True.intro⟩, step227028⟩, True.intro⟩, True.intro⟩, step227029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87154 : Forces 13 101 10 [1,9,0,4,0,6,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148927
  decide +kernel

theorem step148928 : Forces 13 101 11 [1,0,9,4,0,6,0,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step320183 : Forces 13 101 13 [1,10,9,4,0,6,0,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320184 : Forces 13 101 13 [1,10,9,4,12,6,0,8,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step320185 : Forces 13 101 13 [1,10,9,4,0,6,12,8,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step320186 : Forces 13 101 13 [1,10,9,4,0,6,0,8,7,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227030 : Forces 13 101 12 [1,10,9,4,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step320183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320184⟩, True.intro⟩, step320185⟩, True.intro⟩, True.intro⟩, step320186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148929 : Forces 13 101 11 [1,10,9,4,0,6,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227030
  decide +kernel

theorem step148930 : Forces 13 101 11 [1,0,9,4,10,6,0,8,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step227031 : Forces 13 101 12 [1,0,9,4,0,6,10,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227032 : Forces 13 101 12 [1,11,9,4,0,6,10,8,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step227033 : Forces 13 101 12 [1,0,9,4,11,6,10,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step227034 : Forces 13 101 12 [1,0,9,4,0,6,10,8,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148931 : Forces 13 101 11 [1,0,9,4,0,6,10,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step227031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227032⟩, True.intro⟩, True.intro⟩, step227033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148932 : Forces 13 101 11 [1,0,9,4,0,6,0,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87155 : Forces 13 101 10 [1,0,9,4,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step148928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148929⟩, True.intro⟩, True.intro⟩, step148930⟩, True.intro⟩, step148931⟩, True.intro⟩, True.intro⟩, step148932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87156 : Forces 13 101 10 [1,0,0,4,9,6,0,8,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step87157 : Forces 13 101 10 [1,0,0,4,0,6,9,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87158 : Forces 13 101 10 [1,0,0,4,0,6,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42150 : Forces 13 101 9 [1,0,0,4,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step87153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87154⟩, step87155⟩, True.intro⟩, step87156⟩, True.intro⟩, step87157⟩, True.intro⟩, True.intro⟩, step87158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42151 : Forces 13 101 9 [1,0,0,4,0,6,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(63,p 0xca641cc3c72906922082),(755,p 0xca641cc3c72905922082),(63,p 0x9a641cc3c62905922082),(566,p 0x9a641cc3c62904922082),(62,p 0x99e39cc3462904922082),(189,p 0x2278e730d18a40a1082)] ?_
  decide +kernel

theorem step19096 : Forces 13 101 8 [1,0,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42146⟩, step42147⟩, True.intro⟩, step42148⟩, True.intro⟩, step42149⟩, step42150⟩, True.intro⟩, step42151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42152 : Forces 13 101 9 [1,0,0,4,0,6,0,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step227035 : Forces 13 101 12 [1,8,0,4,0,6,0,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227036 : Forces 13 101 12 [1,8,11,4,0,6,0,0,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x329a239cc3462902946)] ?_
  decide +kernel

theorem step227037 : Forces 13 101 12 [1,8,0,4,11,6,0,0,0,7,3,2] [] Required := by
  refine priced 2 [(1,p 0x1344739c20c6),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step388575 : Forces 13 101 14 [1,8,0,4,0,6,11,0,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step388576 : Forces 13 101 14 [1,8,13,4,0,6,11,0,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388577 : Forces 13 101 14 [1,8,0,4,13,6,11,0,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step425093 : Forces 13 101 15 [1,8,0,4,0,6,11,13,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425094 : Forces 13 101 15 [1,8,14,4,0,6,11,13,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x1925281a3148)] ?_
  decide +kernel

theorem step425095 : Forces 13 101 15 [1,8,0,4,14,6,11,13,0,7,3,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step425096 : Forces 13 101 15 [1,8,0,4,0,6,11,13,14,7,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step388578 : Forces 13 101 14 [1,8,0,4,0,6,11,13,0,7,3,2] [] Required := by
  refine splitGap ?_ step425093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425094⟩, True.intro⟩, step425095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388579 : Forces 13 101 14 [1,8,0,4,0,6,11,0,13,7,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x26420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step320187 : Forces 13 101 13 [1,8,0,4,0,6,11,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step388575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388576⟩, True.intro⟩, step388577⟩, True.intro⟩, True.intro⟩, step388578⟩, step388579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227038 : Forces 13 101 12 [1,8,0,4,0,6,11,0,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320187
  decide +kernel

theorem step388580 : Forces 13 101 14 [1,8,0,4,0,6,0,11,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step388581 : Forces 13 101 14 [1,8,13,4,0,6,0,11,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x1925282241cc3462902946)] ?_
  decide +kernel

theorem step425097 : Forces 13 101 15 [1,8,0,4,13,6,0,11,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step425098 : Forces 13 101 15 [1,8,14,4,13,6,0,11,0,7,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step441795 : Forces 13 101 16 [1,8,0,4,13,6,14,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441796 : Forces 13 101 16 [1,8,15,4,13,6,14,11,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step441797 : Forces 13 101 16 [1,8,0,4,13,6,14,11,15,7,3,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step425099 : Forces 13 101 15 [1,8,0,4,13,6,14,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step441795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425100 : Forces 13 101 15 [1,8,0,4,13,6,0,11,14,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x2239cc24418820c2)] ?_
  decide +kernel

theorem step388582 : Forces 13 101 14 [1,8,0,4,13,6,0,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step425097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425099⟩, True.intro⟩, step425100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425101 : Forces 13 101 15 [1,8,0,4,0,6,13,11,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425102 : Forces 13 101 15 [1,8,14,4,0,6,13,11,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x1925281a3148)] ?_
  decide +kernel

theorem step425103 : Forces 13 101 15 [1,8,0,4,14,6,13,11,0,7,3,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step425104 : Forces 13 101 15 [1,8,0,4,0,6,13,11,14,7,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step388583 : Forces 13 101 14 [1,8,0,4,0,6,13,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step425101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425102⟩, True.intro⟩, step425103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388584 : Forces 13 101 14 [1,8,0,4,0,6,0,11,13,7,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step320188 : Forces 13 101 13 [1,8,0,4,0,6,0,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step388580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388581⟩, True.intro⟩, step388582⟩, True.intro⟩, step388583⟩, True.intro⟩, step388584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227039 : Forces 13 101 12 [1,8,0,4,0,6,0,11,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320188
  decide +kernel

theorem step227040 : Forces 13 101 12 [1,8,0,4,0,6,0,0,11,7,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x4d11ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x2239ce)] ?_
  decide +kernel

theorem step148933 : Forces 13 101 11 [1,8,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step227035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227036⟩, True.intro⟩, step227037⟩, True.intro⟩, step227038⟩, step227039⟩, step227040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87159 : Forces 13 101 10 [1,8,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148933
  decide +kernel

theorem step42153 : Forces 13 101 9 [1,8,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step87159
  decide +kernel

theorem step42154 : Forces 13 101 9 [1,0,8,4,0,6,0,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step42155 : Forces 13 101 9 [1,0,0,4,8,6,0,0,0,7,3,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step87160 : Forces 13 101 10 [1,0,0,4,0,6,8,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step87161 : Forces 13 101 10 [1,9,0,4,0,6,8,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87162 : Forces 13 101 10 [1,0,9,4,0,6,8,0,0,7,3,2] [] Required := by
  refine priced 16 [(1,p 0xcae4a0e21061e394818a3122082),(1,p 0xca6420e21061e314814a3122082),(2,p 0x9a2420e14a50a1082),(1,p 0x264210)] ?_
  decide +kernel

theorem step87163 : Forces 13 101 10 [1,0,0,4,9,6,8,0,0,7,3,2] [] Required := by
  refine priced 9998 [(517,p 0x65931071083084146962882),(345,p 0x1944841c58e1882),(862,p 0x1544841c48a1082),(690,p 0x4c842038a1082),(689,p 0x842038a1082)] ?_
  decide +kernel

theorem step227041 : Forces 13 101 12 [1,0,0,4,0,6,8,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step227042 : Forces 13 101 12 [1,11,0,4,0,6,8,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step227043 : Forces 13 101 12 [1,0,11,4,0,6,8,9,0,7,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e29262241481ca3162882),(1,p 0x12948d14a40a1082),(11,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step227044 : Forces 13 101 12 [1,0,0,4,11,6,8,9,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step227045 : Forces 13 101 12 [1,0,0,4,0,6,8,9,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148934 : Forces 13 101 11 [1,0,0,4,0,6,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step227041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227042⟩, step227043⟩, True.intro⟩, step227044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87164 : Forces 13 101 10 [1,0,0,4,0,6,8,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148934
  decide +kernel

theorem step87165 : Forces 13 101 10 [1,0,0,4,0,6,8,0,9,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c420c3c62904922082),(1,p 0x26420e34529048a1082)] ?_
  decide +kernel

theorem step42156 : Forces 13 101 9 [1,0,0,4,0,6,8,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step87160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87161⟩, step87162⟩, True.intro⟩, step87163⟩, True.intro⟩, True.intro⟩, step87164⟩, step87165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87166 : Forces 13 101 10 [1,0,0,4,0,6,0,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step87167 : Forces 13 101 10 [1,9,0,4,0,6,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step227046 : Forces 13 101 12 [1,0,9,4,0,6,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step227047 : Forces 13 101 12 [1,11,9,4,0,6,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step227048 : Forces 13 101 12 [1,0,9,4,11,6,0,8,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step425105 : Forces 13 101 15 [1,0,9,4,0,6,11,8,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step448456 : Forces 13 101 17 [1,14,9,4,0,6,11,8,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450829 : Forces 13 101 19 [1,14,9,4,16,6,11,8,0,7,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450830 : Forces 13 101 19 [1,14,9,4,16,6,11,8,18,7,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step450339 : Forces 13 101 18 [1,14,9,4,16,6,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step450829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448457 : Forces 13 101 17 [1,14,9,4,16,6,11,8,0,7,3,2] [] Required := by
  refine advance 5 7 ?_ step450339
  decide +kernel

theorem step448458 : Forces 13 101 17 [1,14,9,4,0,6,11,8,16,7,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step441798 : Forces 13 101 16 [1,14,9,4,0,6,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step448456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425106 : Forces 13 101 15 [1,14,9,4,0,6,11,8,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step441798
  decide +kernel

theorem step425107 : Forces 13 101 15 [1,0,9,4,14,6,11,8,0,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x192928122082)] ?_
  decide +kernel

theorem step425108 : Forces 13 101 15 [1,0,9,4,0,6,11,8,14,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step388585 : Forces 13 101 14 [1,0,9,4,0,6,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step425105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step425106⟩, True.intro⟩, True.intro⟩, step425107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320189 : Forces 13 101 13 [1,0,9,4,0,6,11,8,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step388585
  decide +kernel

theorem step227049 : Forces 13 101 12 [1,0,9,4,0,6,11,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320189
  decide +kernel

theorem step227050 : Forces 13 101 12 [1,0,9,4,0,6,0,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step148935 : Forces 13 101 11 [1,0,9,4,0,6,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step227046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227047⟩, True.intro⟩, True.intro⟩, step227048⟩, True.intro⟩, step227049⟩, True.intro⟩, step227050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87168 : Forces 13 101 10 [1,0,9,4,0,6,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148935
  decide +kernel

theorem step87169 : Forces 13 101 10 [1,0,0,4,9,6,0,8,0,7,3,2] [] Required := by
  refine priced 10000 [(909,p 0xc98941320e61072883906922082),(455,p 0x4a5244739848a1082),(454,p 0x12948739c38a1082),(909,p 0x94a438a1082),(455,p 0x38a1082)] ?_
  decide +kernel

theorem step227051 : Forces 13 101 12 [1,0,0,4,0,6,9,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step227052 : Forces 13 101 12 [1,11,0,4,0,6,9,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step227053 : Forces 13 101 12 [1,0,11,4,0,6,9,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step227054 : Forces 13 101 12 [1,0,0,4,11,6,9,8,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step227055 : Forces 13 101 12 [1,0,0,4,0,6,9,8,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148936 : Forces 13 101 11 [1,0,0,4,0,6,9,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step227051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227052⟩, step227053⟩, True.intro⟩, step227054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87170 : Forces 13 101 10 [1,0,0,4,0,6,9,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148936
  decide +kernel

theorem step87171 : Forces 13 101 10 [1,0,0,4,0,6,0,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42157 : Forces 13 101 9 [1,0,0,4,0,6,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step87166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87167⟩, step87168⟩, True.intro⟩, step87169⟩, True.intro⟩, step87170⟩, True.intro⟩, step87171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42158 : Forces 13 101 9 [1,0,0,4,0,6,0,0,8,7,3,2] [] Required := by
  refine priced 10002 [(63,p 0xca641cc3c72906922082),(755,p 0xca641cc3c72905922082),(63,p 0x9a641cc3c62905922082),(566,p 0x9a641cc3c62904922082),(62,p 0x99e39cc3462904922082),(189,p 0x2278e730d18a40a1082)] ?_
  decide +kernel

theorem step19097 : Forces 13 101 8 [1,0,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42153⟩, step42154⟩, True.intro⟩, step42155⟩, True.intro⟩, step42156⟩, step42157⟩, step42158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19098 : Forces 13 101 8 [1,0,0,4,0,0,6,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
