import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step84181 : Forces 13 101 10 [1,7,0,5,0,0,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step84182 : Forces 13 101 10 [1,7,9,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x3262925534cf18a40a51852882942),(769,p 0xc98a4934cf3462902946),(1539,p 0x89e318c)] ?_
  decide +kernel

theorem step145143 : Forces 13 101 11 [1,7,0,5,9,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step145144 : Forces 13 101 11 [1,7,10,5,9,0,0,0,3,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223707 : Forces 13 101 12 [1,7,0,5,9,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223708 : Forces 13 101 12 [1,7,11,5,9,10,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step317097 : Forces 13 101 13 [1,7,0,5,9,10,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317098 : Forces 13 101 13 [1,7,12,5,9,10,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step386485 : Forces 13 101 14 [1,7,0,5,9,10,11,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386486 : Forces 13 101 14 [1,7,13,5,9,10,11,12,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step386487 : Forces 13 101 14 [1,7,0,5,9,10,11,12,3,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step317099 : Forces 13 101 13 [1,7,0,5,9,10,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317100 : Forces 13 101 13 [1,7,0,5,9,10,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step223709 : Forces 13 101 12 [1,7,0,5,9,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317099⟩, True.intro⟩, step317100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223710 : Forces 13 101 12 [1,7,0,5,9,10,0,11,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223711 : Forces 13 101 12 [1,7,0,5,9,10,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145145 : Forces 13 101 11 [1,7,0,5,9,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223709⟩, step223710⟩, True.intro⟩, step223711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223712 : Forces 13 101 12 [1,7,0,5,9,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223713 : Forces 13 101 12 [1,7,11,5,9,0,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step317101 : Forces 13 101 13 [1,7,0,5,9,11,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317102 : Forces 13 101 13 [1,7,12,5,9,11,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step317103 : Forces 13 101 13 [1,7,0,5,9,11,10,12,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317104 : Forces 13 101 13 [1,7,0,5,9,11,10,0,3,12,4,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step223714 : Forces 13 101 12 [1,7,0,5,9,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317103⟩, True.intro⟩, step317104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223715 : Forces 13 101 12 [1,7,0,5,9,0,10,11,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223716 : Forces 13 101 12 [1,7,0,5,9,0,10,0,3,11,4,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145146 : Forces 13 101 11 [1,7,0,5,9,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223713⟩, True.intro⟩, True.intro⟩, step223714⟩, True.intro⟩, step223715⟩, True.intro⟩, step223716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223717 : Forces 13 101 12 [1,7,0,5,9,0,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step223718 : Forces 13 101 12 [1,7,11,5,9,0,0,10,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a4134c73143188)] ?_
  decide +kernel

theorem step317105 : Forces 13 101 13 [1,7,0,5,9,11,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317106 : Forces 13 101 13 [1,7,12,5,9,11,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step317107 : Forces 13 101 13 [1,7,0,5,9,11,12,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317108 : Forces 13 101 13 [1,7,0,5,9,11,0,10,3,12,4,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step223719 : Forces 13 101 12 [1,7,0,5,9,11,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317107⟩, True.intro⟩, True.intro⟩, step317108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317109 : Forces 13 101 13 [1,7,0,5,9,0,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317110 : Forces 13 101 13 [1,7,12,5,9,0,11,10,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step317111 : Forces 13 101 13 [1,7,0,5,9,12,11,10,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step317112 : Forces 13 101 13 [1,7,0,5,9,0,11,10,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step223720 : Forces 13 101 12 [1,7,0,5,9,0,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317110⟩, True.intro⟩, True.intro⟩, step317111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223721 : Forces 13 101 12 [1,7,0,5,9,0,0,10,3,11,4,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145147 : Forces 13 101 11 [1,7,0,5,9,0,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223718⟩, True.intro⟩, True.intro⟩, step223719⟩, step223720⟩, True.intro⟩, True.intro⟩, step223721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145148 : Forces 13 101 11 [1,7,0,5,9,0,0,0,3,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step84183 : Forces 13 101 10 [1,7,0,5,9,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145144⟩, True.intro⟩, True.intro⟩, step145145⟩, step145146⟩, step145147⟩, True.intro⟩, step145148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145149 : Forces 13 101 11 [1,7,0,5,0,9,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223722 : Forces 13 101 12 [1,7,10,5,0,9,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step223723 : Forces 13 101 12 [1,7,10,5,11,9,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317113 : Forces 13 101 13 [1,7,10,5,0,9,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317114 : Forces 13 101 13 [1,7,10,5,12,9,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step317115 : Forces 13 101 13 [1,7,10,5,0,9,11,12,3,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step317116 : Forces 13 101 13 [1,7,10,5,0,9,11,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223724 : Forces 13 101 12 [1,7,10,5,0,9,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317114⟩, True.intro⟩, True.intro⟩, step317115⟩, True.intro⟩, step317116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317117 : Forces 13 101 13 [1,7,10,5,0,9,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317118 : Forces 13 101 13 [1,7,10,5,12,9,0,11,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step317119 : Forces 13 101 13 [1,7,10,5,0,9,12,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step317120 : Forces 13 101 13 [1,7,10,5,0,9,0,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223725 : Forces 13 101 12 [1,7,10,5,0,9,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317118⟩, True.intro⟩, step317119⟩, True.intro⟩, True.intro⟩, step317120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223726 : Forces 13 101 12 [1,7,10,5,0,9,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145150 : Forces 13 101 11 [1,7,10,5,0,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223723⟩, True.intro⟩, step223724⟩, step223725⟩, True.intro⟩, step223726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223727 : Forces 13 101 12 [1,7,0,5,10,9,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223728 : Forces 13 101 12 [1,7,11,5,10,9,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step317121 : Forces 13 101 13 [1,7,0,5,10,9,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317122 : Forces 13 101 13 [1,7,12,5,10,9,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step317123 : Forces 13 101 13 [1,7,0,5,10,9,11,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317124 : Forces 13 101 13 [1,7,0,5,10,9,11,0,3,12,4,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step223729 : Forces 13 101 12 [1,7,0,5,10,9,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317123⟩, True.intro⟩, step317124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317125 : Forces 13 101 13 [1,7,0,5,10,9,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317126 : Forces 13 101 13 [1,7,12,5,10,9,0,11,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step386488 : Forces 13 101 14 [1,7,0,5,10,9,12,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386489 : Forces 13 101 14 [1,7,13,5,10,9,12,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step386490 : Forces 13 101 14 [1,7,0,5,10,9,12,11,3,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step317127 : Forces 13 101 13 [1,7,0,5,10,9,12,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317128 : Forces 13 101 13 [1,7,0,5,10,9,0,11,3,12,4,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step223730 : Forces 13 101 12 [1,7,0,5,10,9,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317127⟩, True.intro⟩, True.intro⟩, step317128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223731 : Forces 13 101 12 [1,7,0,5,10,9,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145151 : Forces 13 101 11 [1,7,0,5,10,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223729⟩, step223730⟩, True.intro⟩, step223731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223732 : Forces 13 101 12 [1,7,0,5,0,9,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step223733 : Forces 13 101 12 [1,7,11,5,0,9,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step317129 : Forces 13 101 13 [1,7,0,5,11,9,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317130 : Forces 13 101 13 [1,7,12,5,11,9,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step317131 : Forces 13 101 13 [1,7,0,5,11,9,10,12,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317132 : Forces 13 101 13 [1,7,0,5,11,9,10,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223734 : Forces 13 101 12 [1,7,0,5,11,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317131⟩, True.intro⟩, step317132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317133 : Forces 13 101 13 [1,7,0,5,0,9,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317134 : Forces 13 101 13 [1,7,12,5,0,9,10,11,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step317135 : Forces 13 101 13 [1,7,0,5,12,9,10,11,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step317136 : Forces 13 101 13 [1,7,0,5,0,9,10,11,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step223735 : Forces 13 101 12 [1,7,0,5,0,9,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317134⟩, True.intro⟩, step317135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223736 : Forces 13 101 12 [1,7,0,5,0,9,10,0,3,11,4,2] [] Required := by
  refine priced 10000 [(435,p 0x324a0e25061e39482c418820c2),(869,p 0x1525071e314824418820c2),(870,p 0x4a1034529020c6)] ?_
  decide +kernel

theorem step145152 : Forces 13 101 11 [1,7,0,5,0,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223733⟩, True.intro⟩, step223734⟩, True.intro⟩, True.intro⟩, step223735⟩, True.intro⟩, step223736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223737 : Forces 13 101 12 [1,7,0,5,0,9,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step317137 : Forces 13 101 13 [1,7,11,5,0,9,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317138 : Forces 13 101 13 [1,7,11,5,12,9,0,10,3,0,4,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520992730939439c8),(3,p 0x64c5245a904c939839ca)] ?_
  decide +kernel

theorem step423494 : Forces 13 101 15 [1,7,11,5,0,9,12,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step423495 : Forces 13 101 15 [1,7,11,5,14,9,12,10,3,0,4,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step423496 : Forces 13 101 15 [1,7,11,5,0,9,12,10,3,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step386491 : Forces 13 101 14 [1,7,11,5,0,9,12,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317139 : Forces 13 101 13 [1,7,11,5,0,9,12,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386491
  decide +kernel

theorem step317140 : Forces 13 101 13 [1,7,11,5,0,9,0,10,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step223738 : Forces 13 101 12 [1,7,11,5,0,9,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317138⟩, True.intro⟩, step317139⟩, True.intro⟩, True.intro⟩, step317140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317141 : Forces 13 101 13 [1,7,0,5,11,9,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317142 : Forces 13 101 13 [1,7,12,5,11,9,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step317143 : Forces 13 101 13 [1,7,0,5,11,9,12,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317144 : Forces 13 101 13 [1,7,0,5,11,9,0,10,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223739 : Forces 13 101 12 [1,7,0,5,11,9,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317143⟩, True.intro⟩, True.intro⟩, step317144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317145 : Forces 13 101 13 [1,7,0,5,0,9,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317146 : Forces 13 101 13 [1,7,12,5,0,9,11,10,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step317147 : Forces 13 101 13 [1,7,0,5,12,9,11,10,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step317148 : Forces 13 101 13 [1,7,0,5,0,9,11,10,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step223740 : Forces 13 101 12 [1,7,0,5,0,9,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317146⟩, True.intro⟩, step317147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223741 : Forces 13 101 12 [1,7,0,5,0,9,0,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145153 : Forces 13 101 11 [1,7,0,5,0,9,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223738⟩, True.intro⟩, step223739⟩, True.intro⟩, step223740⟩, True.intro⟩, True.intro⟩, step223741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145154 : Forces 13 101 11 [1,7,0,5,0,9,0,0,3,10,4,2] [] Required := by
  refine priced 10000 [(526,p 0x65324e61e39482c418820c2),(1053,p 0x5531ce61e314824418820c2),(526,p 0x739c294a)] ?_
  decide +kernel

theorem step84184 : Forces 13 101 10 [1,7,0,5,0,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145150⟩, True.intro⟩, step145151⟩, True.intro⟩, step145152⟩, step145153⟩, True.intro⟩, step145154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145155 : Forces 13 101 11 [1,7,0,5,0,0,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step223742 : Forces 13 101 12 [1,7,10,5,0,0,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223743 : Forces 13 101 12 [1,7,10,5,11,0,9,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step317149 : Forces 13 101 13 [1,7,10,5,0,11,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317150 : Forces 13 101 13 [1,7,10,5,12,11,9,0,3,0,4,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step317151 : Forces 13 101 13 [1,7,10,5,0,11,9,12,3,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step317152 : Forces 13 101 13 [1,7,10,5,0,11,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223744 : Forces 13 101 12 [1,7,10,5,0,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317150⟩, True.intro⟩, True.intro⟩, step317151⟩, True.intro⟩, step317152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223745 : Forces 13 101 12 [1,7,10,5,0,0,9,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step223746 : Forces 13 101 12 [1,7,10,5,0,0,9,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145156 : Forces 13 101 11 [1,7,10,5,0,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223743⟩, step223744⟩, True.intro⟩, step223745⟩, True.intro⟩, step223746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223747 : Forces 13 101 12 [1,7,0,5,10,0,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223748 : Forces 13 101 12 [1,7,11,5,10,0,9,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step317153 : Forces 13 101 13 [1,7,0,5,10,11,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317154 : Forces 13 101 13 [1,7,12,5,10,11,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step317155 : Forces 13 101 13 [1,7,0,5,10,11,9,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317156 : Forces 13 101 13 [1,7,0,5,10,11,9,0,3,12,4,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step223749 : Forces 13 101 12 [1,7,0,5,10,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317155⟩, True.intro⟩, step317156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317157 : Forces 13 101 13 [1,7,0,5,10,0,9,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317158 : Forces 13 101 13 [1,7,12,5,10,0,9,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step386492 : Forces 13 101 14 [1,7,0,5,10,12,9,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386493 : Forces 13 101 14 [1,7,13,5,10,12,9,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step386494 : Forces 13 101 14 [1,7,0,5,10,12,9,11,3,13,4,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step317159 : Forces 13 101 13 [1,7,0,5,10,12,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317160 : Forces 13 101 13 [1,7,0,5,10,0,9,11,3,12,4,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step223750 : Forces 13 101 12 [1,7,0,5,10,0,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317158⟩, True.intro⟩, True.intro⟩, step317159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223751 : Forces 13 101 12 [1,7,0,5,10,0,9,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145157 : Forces 13 101 11 [1,7,0,5,10,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223748⟩, True.intro⟩, True.intro⟩, step223749⟩, True.intro⟩, step223750⟩, True.intro⟩, step223751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223752 : Forces 13 101 12 [1,7,0,5,0,10,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step223753 : Forces 13 101 12 [1,7,11,5,0,10,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step317161 : Forces 13 101 13 [1,7,0,5,11,10,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317162 : Forces 13 101 13 [1,7,12,5,11,10,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step317163 : Forces 13 101 13 [1,7,0,5,11,10,9,12,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step317164 : Forces 13 101 13 [1,7,0,5,11,10,9,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223754 : Forces 13 101 12 [1,7,0,5,11,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317163⟩, True.intro⟩, step317164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317165 : Forces 13 101 13 [1,7,0,5,0,10,9,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317166 : Forces 13 101 13 [1,7,12,5,0,10,9,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step386495 : Forces 13 101 14 [1,7,0,5,12,10,9,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386496 : Forces 13 101 14 [1,7,13,5,12,10,9,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step386497 : Forces 13 101 14 [1,7,0,5,12,10,9,11,3,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step317167 : Forces 13 101 13 [1,7,0,5,12,10,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317168 : Forces 13 101 13 [1,7,0,5,0,10,9,11,3,12,4,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step223755 : Forces 13 101 12 [1,7,0,5,0,10,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317166⟩, True.intro⟩, step317167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223756 : Forces 13 101 12 [1,7,0,5,0,10,9,0,3,11,4,2] [] Required := by
  refine priced 10000 [(435,p 0x324a0e25061e39482c418820c2),(869,p 0x1525071e314824418820c2),(870,p 0x4a1034529020c6)] ?_
  decide +kernel

theorem step145158 : Forces 13 101 11 [1,7,0,5,0,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223753⟩, True.intro⟩, step223754⟩, True.intro⟩, True.intro⟩, step223755⟩, True.intro⟩, step223756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223757 : Forces 13 101 12 [1,7,0,5,0,0,9,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223758 : Forces 13 101 12 [1,7,11,5,0,0,9,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step317169 : Forces 13 101 13 [1,7,0,5,11,0,9,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317170 : Forces 13 101 13 [1,7,12,5,11,0,9,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step423497 : Forces 13 101 15 [1,7,0,5,11,12,9,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423498 : Forces 13 101 15 [1,7,14,5,11,12,9,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step423499 : Forces 13 101 15 [1,7,0,5,11,12,9,10,3,14,4,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step386498 : Forces 13 101 14 [1,7,0,5,11,12,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317171 : Forces 13 101 13 [1,7,0,5,11,12,9,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386498
  decide +kernel

theorem step317172 : Forces 13 101 13 [1,7,0,5,11,0,9,10,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223759 : Forces 13 101 12 [1,7,0,5,11,0,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317170⟩, True.intro⟩, True.intro⟩, step317171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317173 : Forces 13 101 13 [1,7,0,5,0,11,9,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317174 : Forces 13 101 13 [1,7,12,5,0,11,9,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step423500 : Forces 13 101 15 [1,7,0,5,12,11,9,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423501 : Forces 13 101 15 [1,7,14,5,12,11,9,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step423502 : Forces 13 101 15 [1,7,0,5,12,11,9,10,3,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step386499 : Forces 13 101 14 [1,7,0,5,12,11,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317175 : Forces 13 101 13 [1,7,0,5,12,11,9,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386499
  decide +kernel

theorem step317176 : Forces 13 101 13 [1,7,0,5,0,11,9,10,3,12,4,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step223760 : Forces 13 101 12 [1,7,0,5,0,11,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317174⟩, True.intro⟩, step317175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223761 : Forces 13 101 12 [1,7,0,5,0,0,9,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step145159 : Forces 13 101 11 [1,7,0,5,0,0,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223758⟩, True.intro⟩, step223759⟩, step223760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145160 : Forces 13 101 11 [1,7,0,5,0,0,9,0,3,10,4,2] [] Required := by
  refine priced 10003 [(571,p 0x64a41c99e39482c418820c2),(858,p 0x54941c79e39482c418820c2)] ?_
  decide +kernel

theorem step84185 : Forces 13 101 10 [1,7,0,5,0,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145156⟩, True.intro⟩, step145157⟩, step145158⟩, True.intro⟩, step145159⟩, True.intro⟩, step145160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145161 : Forces 13 101 11 [1,7,0,5,0,0,0,9,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step145162 : Forces 13 101 11 [1,7,10,5,0,0,0,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step223762 : Forces 13 101 12 [1,7,0,5,10,0,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step223763 : Forces 13 101 12 [1,7,11,5,10,0,0,9,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a4134c73143188)] ?_
  decide +kernel

theorem step386500 : Forces 13 101 14 [1,7,0,5,10,11,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386501 : Forces 13 101 14 [1,7,13,5,10,11,0,9,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step423503 : Forces 13 101 15 [1,7,0,5,10,11,13,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423504 : Forces 13 101 15 [1,7,14,5,10,11,13,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step423505 : Forces 13 101 15 [1,7,0,5,10,11,13,9,3,14,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step386502 : Forces 13 101 14 [1,7,0,5,10,11,13,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386503 : Forces 13 101 14 [1,7,0,5,10,11,0,9,3,13,4,2] [] Required := by
  refine priced 7 [(1,p 0x990730739439c82c418820c2)] ?_
  decide +kernel

theorem step317177 : Forces 13 101 13 [1,7,0,5,10,11,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386502⟩, True.intro⟩, True.intro⟩, step386503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223764 : Forces 13 101 12 [1,7,0,5,10,11,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317177
  decide +kernel

theorem step386504 : Forces 13 101 14 [1,7,0,5,10,0,11,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step386505 : Forces 13 101 14 [1,7,13,5,10,0,11,9,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step386506 : Forces 13 101 14 [1,7,0,5,10,13,11,9,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step386507 : Forces 13 101 14 [1,7,0,5,10,0,11,9,3,13,4,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step317178 : Forces 13 101 13 [1,7,0,5,10,0,11,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386505⟩, True.intro⟩, True.intro⟩, step386506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223765 : Forces 13 101 12 [1,7,0,5,10,0,11,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317178
  decide +kernel

theorem step223766 : Forces 13 101 12 [1,7,0,5,10,0,0,9,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145163 : Forces 13 101 11 [1,7,0,5,10,0,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step223762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223763⟩, True.intro⟩, True.intro⟩, step223764⟩, step223765⟩, True.intro⟩, True.intro⟩, step223766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223767 : Forces 13 101 12 [1,7,0,5,0,10,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223768 : Forces 13 101 12 [1,7,11,5,0,10,0,9,3,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730f1ca40c51852882942),(555,p 0xc98a48c520992730f18a40a51852882942),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step386508 : Forces 13 101 14 [1,7,0,5,11,10,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386509 : Forces 13 101 14 [1,7,13,5,11,10,0,9,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step423506 : Forces 13 101 15 [1,7,0,5,11,10,13,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423507 : Forces 13 101 15 [1,7,14,5,11,10,13,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step423508 : Forces 13 101 15 [1,7,0,5,11,10,13,9,3,14,4,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step386510 : Forces 13 101 14 [1,7,0,5,11,10,13,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386511 : Forces 13 101 14 [1,7,0,5,11,10,0,9,3,13,4,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step317179 : Forces 13 101 13 [1,7,0,5,11,10,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386510⟩, True.intro⟩, True.intro⟩, step386511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223769 : Forces 13 101 12 [1,7,0,5,11,10,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317179
  decide +kernel

theorem step386512 : Forces 13 101 14 [1,7,0,5,0,10,11,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386513 : Forces 13 101 14 [1,7,13,5,0,10,11,9,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step386514 : Forces 13 101 14 [1,7,0,5,13,10,11,9,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step386515 : Forces 13 101 14 [1,7,0,5,0,10,11,9,3,13,4,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step317180 : Forces 13 101 13 [1,7,0,5,0,10,11,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386513⟩, True.intro⟩, step386514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223770 : Forces 13 101 12 [1,7,0,5,0,10,11,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317180
  decide +kernel

theorem step223771 : Forces 13 101 12 [1,7,0,5,0,10,0,9,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145164 : Forces 13 101 11 [1,7,0,5,0,10,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step223767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223768⟩, True.intro⟩, step223769⟩, True.intro⟩, step223770⟩, True.intro⟩, True.intro⟩, step223771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223772 : Forces 13 101 12 [1,7,0,5,0,0,10,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223773 : Forces 13 101 12 [1,7,11,5,0,0,10,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step386516 : Forces 13 101 14 [1,7,0,5,11,0,10,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step423509 : Forces 13 101 15 [1,7,13,5,11,0,10,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423510 : Forces 13 101 15 [1,7,13,5,11,14,10,9,3,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step423511 : Forces 13 101 15 [1,7,13,5,11,0,10,9,3,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step386517 : Forces 13 101 14 [1,7,13,5,11,0,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423512 : Forces 13 101 15 [1,7,0,5,11,13,10,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423513 : Forces 13 101 15 [1,7,14,5,11,13,10,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step423514 : Forces 13 101 15 [1,7,0,5,11,13,10,9,3,14,4,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step386518 : Forces 13 101 14 [1,7,0,5,11,13,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386519 : Forces 13 101 14 [1,7,0,5,11,0,10,9,3,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step317181 : Forces 13 101 13 [1,7,0,5,11,0,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386517⟩, True.intro⟩, True.intro⟩, step386518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223774 : Forces 13 101 12 [1,7,0,5,11,0,10,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317181
  decide +kernel

theorem step386520 : Forces 13 101 14 [1,7,0,5,0,11,10,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386521 : Forces 13 101 14 [1,7,13,5,0,11,10,9,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step423515 : Forces 13 101 15 [1,7,0,5,13,11,10,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423516 : Forces 13 101 15 [1,7,14,5,13,11,10,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step423517 : Forces 13 101 15 [1,7,0,5,13,11,10,9,3,14,4,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step386522 : Forces 13 101 14 [1,7,0,5,13,11,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386523 : Forces 13 101 14 [1,7,0,5,0,11,10,9,3,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step317182 : Forces 13 101 13 [1,7,0,5,0,11,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386521⟩, True.intro⟩, step386522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223775 : Forces 13 101 12 [1,7,0,5,0,11,10,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317182
  decide +kernel

theorem step223776 : Forces 13 101 12 [1,7,0,5,0,0,10,9,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step145165 : Forces 13 101 11 [1,7,0,5,0,0,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step223772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223773⟩, True.intro⟩, step223774⟩, step223775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145166 : Forces 13 101 11 [1,7,0,5,0,0,0,9,3,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step84186 : Forces 13 101 10 [1,7,0,5,0,0,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step145161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145162⟩, True.intro⟩, step145163⟩, step145164⟩, step145165⟩, True.intro⟩, True.intro⟩, step145166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84187 : Forces 13 101 10 [1,7,0,5,0,0,0,0,3,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step40568 : Forces 13 101 9 [1,7,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84182⟩, True.intro⟩, step84183⟩, step84184⟩, step84185⟩, step84186⟩, True.intro⟩, step84187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18331 : Forces 13 101 8 [1,7,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step40568
  decide +kernel

theorem step18332 : Forces 13 101 8 [1,0,7,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10003 [(308,p 0x64c524ca699e394818a3162882),(230,p 0x64c524aa699e394818a3162882),(539,p 0x64c524aa699e314814a3122082),(308,p 0x64c5249a689a294814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

end Pure13L101
