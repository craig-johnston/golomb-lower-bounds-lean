import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40360 : Forces 13 101 9 [1,5,0,0,0,4,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step144804 : Forces 13 101 11 [1,5,8,0,0,4,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step223279 : Forces 13 101 12 [1,5,8,10,0,4,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step223280 : Forces 13 101 12 [1,5,8,10,11,4,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step316758 : Forces 13 101 13 [1,5,8,10,0,4,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316759 : Forces 13 101 13 [1,5,8,10,12,4,11,0,3,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step316760 : Forces 13 101 13 [1,5,8,10,0,4,11,12,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316761 : Forces 13 101 13 [1,5,8,10,0,4,11,0,3,12,7,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step223281 : Forces 13 101 12 [1,5,8,10,0,4,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316759⟩, True.intro⟩, True.intro⟩, step316760⟩, True.intro⟩, step316761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223282 : Forces 13 101 12 [1,5,8,10,0,4,0,11,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223283 : Forces 13 101 12 [1,5,8,10,0,4,0,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144805 : Forces 13 101 11 [1,5,8,10,0,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223280⟩, True.intro⟩, step223281⟩, step223282⟩, True.intro⟩, step223283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144806 : Forces 13 101 11 [1,5,8,0,10,4,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step144807 : Forces 13 101 11 [1,5,8,0,0,4,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144808 : Forces 13 101 11 [1,5,8,0,0,4,0,10,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144809 : Forces 13 101 11 [1,5,8,0,0,4,0,0,3,10,7,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83871 : Forces 13 101 10 [1,5,8,0,0,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144805⟩, step144806⟩, True.intro⟩, step144807⟩, step144808⟩, True.intro⟩, step144809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40361 : Forces 13 101 9 [1,5,8,0,0,4,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83871
  decide +kernel

theorem step144810 : Forces 13 101 11 [1,5,0,8,0,4,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223284 : Forces 13 101 12 [1,5,10,8,0,4,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step223285 : Forces 13 101 12 [1,5,10,8,11,4,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step223286 : Forces 13 101 12 [1,5,10,8,0,4,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step316762 : Forces 13 101 13 [1,5,10,8,0,4,0,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step316763 : Forces 13 101 13 [1,5,10,8,12,4,0,11,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316764 : Forces 13 101 13 [1,5,10,8,0,4,12,11,3,0,7,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step316765 : Forces 13 101 13 [1,5,10,8,0,4,0,11,3,12,7,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step223287 : Forces 13 101 12 [1,5,10,8,0,4,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step316762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316763⟩, True.intro⟩, step316764⟩, True.intro⟩, True.intro⟩, step316765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223288 : Forces 13 101 12 [1,5,10,8,0,4,0,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144811 : Forces 13 101 11 [1,5,10,8,0,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223285⟩, True.intro⟩, step223286⟩, step223287⟩, True.intro⟩, step223288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223289 : Forces 13 101 12 [1,5,0,8,10,4,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223290 : Forces 13 101 12 [1,5,11,8,10,4,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step316766 : Forces 13 101 13 [1,5,0,8,10,4,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316767 : Forces 13 101 13 [1,5,12,8,10,4,11,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step316768 : Forces 13 101 13 [1,5,0,8,10,4,11,12,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316769 : Forces 13 101 13 [1,5,0,8,10,4,11,0,3,12,7,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step223291 : Forces 13 101 12 [1,5,0,8,10,4,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316768⟩, True.intro⟩, step316769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223292 : Forces 13 101 12 [1,5,0,8,10,4,0,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223293 : Forces 13 101 12 [1,5,0,8,10,4,0,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144812 : Forces 13 101 11 [1,5,0,8,10,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223291⟩, step223292⟩, True.intro⟩, step223293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223294 : Forces 13 101 12 [1,5,0,8,0,4,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step316770 : Forces 13 101 13 [1,5,11,8,0,4,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316771 : Forces 13 101 13 [1,5,11,8,12,4,10,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316772 : Forces 13 101 13 [1,5,11,8,0,4,10,12,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step316773 : Forces 13 101 13 [1,5,11,8,0,4,10,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step223295 : Forces 13 101 12 [1,5,11,8,0,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316771⟩, True.intro⟩, True.intro⟩, step316772⟩, True.intro⟩, step316773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316774 : Forces 13 101 13 [1,5,0,8,11,4,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316775 : Forces 13 101 13 [1,5,12,8,11,4,10,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step316776 : Forces 13 101 13 [1,5,0,8,11,4,10,12,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316777 : Forces 13 101 13 [1,5,0,8,11,4,10,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step223296 : Forces 13 101 12 [1,5,0,8,11,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316776⟩, True.intro⟩, step316777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223297 : Forces 13 101 12 [1,5,0,8,0,4,10,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223298 : Forces 13 101 12 [1,5,0,8,0,4,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144813 : Forces 13 101 11 [1,5,0,8,0,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223295⟩, True.intro⟩, step223296⟩, True.intro⟩, True.intro⟩, step223297⟩, True.intro⟩, step223298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223299 : Forces 13 101 12 [1,5,0,8,0,4,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step316778 : Forces 13 101 13 [1,5,11,8,0,4,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step316779 : Forces 13 101 13 [1,5,11,8,12,4,0,10,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316780 : Forces 13 101 13 [1,5,11,8,0,4,12,10,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step316781 : Forces 13 101 13 [1,5,11,8,0,4,0,10,3,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step223300 : Forces 13 101 12 [1,5,11,8,0,4,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316779⟩, True.intro⟩, step316780⟩, True.intro⟩, True.intro⟩, step316781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316782 : Forces 13 101 13 [1,5,0,8,11,4,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316783 : Forces 13 101 13 [1,5,12,8,11,4,0,10,3,0,7,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520a94730939439c8),(1,p 0x64c52462904c939841ca),(3,p 0x64c52452904c939839ca)] ?_
  decide +kernel

theorem step316784 : Forces 13 101 13 [1,5,0,8,11,4,12,10,3,0,7,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520528e34618830c2),(535,p 0xc98a48c520528e34518828c2),(179,p 0x64c524629034518828c2),(178,p 0x64c524529024318818c2)] ?_
  decide +kernel

theorem step316785 : Forces 13 101 13 [1,5,0,8,11,4,0,10,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step223301 : Forces 13 101 12 [1,5,0,8,11,4,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316784⟩, True.intro⟩, True.intro⟩, step316785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316786 : Forces 13 101 13 [1,5,0,8,0,4,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316787 : Forces 13 101 13 [1,5,12,8,0,4,11,10,3,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step316788 : Forces 13 101 13 [1,5,0,8,12,4,11,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step316789 : Forces 13 101 13 [1,5,0,8,0,4,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step223302 : Forces 13 101 12 [1,5,0,8,0,4,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316787⟩, True.intro⟩, step316788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223303 : Forces 13 101 12 [1,5,0,8,0,4,0,10,3,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144814 : Forces 13 101 11 [1,5,0,8,0,4,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step223299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223300⟩, True.intro⟩, step223301⟩, True.intro⟩, step223302⟩, True.intro⟩, True.intro⟩, step223303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223304 : Forces 13 101 12 [1,5,0,8,0,4,0,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223305 : Forces 13 101 12 [1,5,11,8,0,4,0,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step223306 : Forces 13 101 12 [1,5,0,8,11,4,0,0,3,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step223307 : Forces 13 101 12 [1,5,0,8,0,4,11,0,3,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x2a4a0e21061e314824418820c2),(1,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step223308 : Forces 13 101 12 [1,5,0,8,0,4,0,11,3,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144815 : Forces 13 101 11 [1,5,0,8,0,4,0,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step223304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223305⟩, True.intro⟩, step223306⟩, True.intro⟩, step223307⟩, step223308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83872 : Forces 13 101 10 [1,5,0,8,0,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144811⟩, True.intro⟩, step144812⟩, True.intro⟩, step144813⟩, step144814⟩, True.intro⟩, step144815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40362 : Forces 13 101 9 [1,5,0,8,0,4,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83872
  decide +kernel

theorem step144816 : Forces 13 101 11 [1,5,0,0,8,4,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step223309 : Forces 13 101 12 [1,5,10,0,8,4,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223310 : Forces 13 101 12 [1,5,10,11,8,4,0,0,3,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step223311 : Forces 13 101 12 [1,5,10,0,8,4,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step386259 : Forces 13 101 14 [1,5,10,0,8,4,0,11,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386260 : Forces 13 101 14 [1,5,10,13,8,4,0,11,3,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386261 : Forces 13 101 14 [1,5,10,0,8,4,13,11,3,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step386262 : Forces 13 101 14 [1,5,10,0,8,4,0,11,3,13,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316790 : Forces 13 101 13 [1,5,10,0,8,4,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step386259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386260⟩, True.intro⟩, True.intro⟩, step386261⟩, True.intro⟩, True.intro⟩, step386262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223312 : Forces 13 101 12 [1,5,10,0,8,4,0,11,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316790
  decide +kernel

theorem step223313 : Forces 13 101 12 [1,5,10,0,8,4,0,0,3,11,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a78e73073943108)] ?_
  decide +kernel

theorem step144817 : Forces 13 101 11 [1,5,10,0,8,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223310⟩, True.intro⟩, True.intro⟩, step223311⟩, step223312⟩, True.intro⟩, step223313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223314 : Forces 13 101 12 [1,5,0,10,8,4,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223315 : Forces 13 101 12 [1,5,11,10,8,4,0,0,3,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step386263 : Forces 13 101 14 [1,5,0,10,8,4,11,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386264 : Forces 13 101 14 [1,5,13,10,8,4,11,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386265 : Forces 13 101 14 [1,5,0,10,8,4,11,13,3,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step386266 : Forces 13 101 14 [1,5,0,10,8,4,11,0,3,13,7,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step316791 : Forces 13 101 13 [1,5,0,10,8,4,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386265⟩, True.intro⟩, step386266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223316 : Forces 13 101 12 [1,5,0,10,8,4,11,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316791
  decide +kernel

theorem step386267 : Forces 13 101 14 [1,5,0,10,8,4,0,11,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386268 : Forces 13 101 14 [1,5,13,10,8,4,0,11,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step386269 : Forces 13 101 14 [1,5,0,10,8,4,13,11,3,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step386270 : Forces 13 101 14 [1,5,0,10,8,4,0,11,3,13,7,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step316792 : Forces 13 101 13 [1,5,0,10,8,4,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step386267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386269⟩, True.intro⟩, True.intro⟩, step386270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223317 : Forces 13 101 12 [1,5,0,10,8,4,0,11,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316792
  decide +kernel

theorem step223318 : Forces 13 101 12 [1,5,0,10,8,4,0,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144818 : Forces 13 101 11 [1,5,0,10,8,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223316⟩, step223317⟩, True.intro⟩, step223318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223319 : Forces 13 101 12 [1,5,0,0,8,4,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386271 : Forces 13 101 14 [1,5,11,0,8,4,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440722 : Forces 13 101 16 [1,5,11,13,8,4,10,0,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440723 : Forces 13 101 16 [1,5,11,13,8,4,10,15,3,0,7,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step440724 : Forces 13 101 16 [1,5,11,13,8,4,10,0,3,15,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step423381 : Forces 13 101 15 [1,5,11,13,8,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step440722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440723⟩, True.intro⟩, step440724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386272 : Forces 13 101 14 [1,5,11,13,8,4,10,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step423381
  decide +kernel

theorem step386273 : Forces 13 101 14 [1,5,11,0,8,4,10,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386274 : Forces 13 101 14 [1,5,11,0,8,4,10,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316793 : Forces 13 101 13 [1,5,11,0,8,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386273⟩, True.intro⟩, step386274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223320 : Forces 13 101 12 [1,5,11,0,8,4,10,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316793
  decide +kernel

theorem step386275 : Forces 13 101 14 [1,5,0,11,8,4,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386276 : Forces 13 101 14 [1,5,13,11,8,4,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step386277 : Forces 13 101 14 [1,5,0,11,8,4,10,13,3,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step386278 : Forces 13 101 14 [1,5,0,11,8,4,10,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316794 : Forces 13 101 13 [1,5,0,11,8,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386277⟩, True.intro⟩, step386278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223321 : Forces 13 101 12 [1,5,0,11,8,4,10,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316794
  decide +kernel

theorem step223322 : Forces 13 101 12 [1,5,0,0,8,4,10,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223323 : Forces 13 101 12 [1,5,0,0,8,4,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144819 : Forces 13 101 11 [1,5,0,0,8,4,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223320⟩, step223321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223322⟩, True.intro⟩, step223323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223324 : Forces 13 101 12 [1,5,0,0,8,4,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step423382 : Forces 13 101 15 [1,5,11,0,8,4,0,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423383 : Forces 13 101 15 [1,5,11,14,8,4,0,10,3,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step440725 : Forces 13 101 16 [1,5,11,0,8,4,14,10,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440726 : Forces 13 101 16 [1,5,11,15,8,4,14,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440727 : Forces 13 101 16 [1,5,11,0,8,4,14,10,3,15,7,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step423384 : Forces 13 101 15 [1,5,11,0,8,4,14,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step440725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423385 : Forces 13 101 15 [1,5,11,0,8,4,0,10,3,14,7,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step386279 : Forces 13 101 14 [1,5,11,0,8,4,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step423382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423383⟩, True.intro⟩, True.intro⟩, step423384⟩, True.intro⟩, True.intro⟩, step423385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316795 : Forces 13 101 13 [1,5,11,0,8,4,0,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step386279
  decide +kernel

theorem step223325 : Forces 13 101 12 [1,5,11,0,8,4,0,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316795
  decide +kernel

theorem step423386 : Forces 13 101 15 [1,5,0,11,8,4,0,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423387 : Forces 13 101 15 [1,5,14,11,8,4,0,10,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step423388 : Forces 13 101 15 [1,5,0,11,8,4,14,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step423389 : Forces 13 101 15 [1,5,0,11,8,4,0,10,3,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step386280 : Forces 13 101 14 [1,5,0,11,8,4,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step423386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423388⟩, True.intro⟩, True.intro⟩, step423389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316796 : Forces 13 101 13 [1,5,0,11,8,4,0,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step386280
  decide +kernel

theorem step223326 : Forces 13 101 12 [1,5,0,11,8,4,0,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316796
  decide +kernel

theorem step423390 : Forces 13 101 15 [1,5,0,0,8,4,11,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step447971 : Forces 13 101 17 [1,5,14,0,8,4,11,10,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447972 : Forces 13 101 17 [1,5,14,16,8,4,11,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step447973 : Forces 13 101 17 [1,5,14,0,8,4,11,10,3,16,7,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step440728 : Forces 13 101 16 [1,5,14,0,8,4,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step447971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423391 : Forces 13 101 15 [1,5,14,0,8,4,11,10,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step440728
  decide +kernel

theorem step423392 : Forces 13 101 15 [1,5,0,14,8,4,11,10,3,0,7,2] [] Required := by
  refine priced 10002 [(370,p 0x326292314818a38c518528a3c718838c2),(371,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step423393 : Forces 13 101 15 [1,5,0,0,8,4,11,10,3,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step386281 : Forces 13 101 14 [1,5,0,0,8,4,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step423390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423391⟩, step423392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316797 : Forces 13 101 13 [1,5,0,0,8,4,11,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step386281
  decide +kernel

theorem step223327 : Forces 13 101 12 [1,5,0,0,8,4,11,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316797
  decide +kernel

theorem step223328 : Forces 13 101 12 [1,5,0,0,8,4,0,10,3,11,7,2] [] Required := by
  refine priced 3 [(1,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step144820 : Forces 13 101 11 [1,5,0,0,8,4,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step223324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223325⟩, step223326⟩, True.intro⟩, True.intro⟩, step223327⟩, True.intro⟩, True.intro⟩, step223328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144821 : Forces 13 101 11 [1,5,0,0,8,4,0,0,3,10,7,2] [] Required := by
  refine priced 9999 [(1176,p 0x5531ce60e728d24318818c2),(589,p 0x54f1ce60e728d1c318818c2),(588,p 0x4cf1ce60e728d1c318818c2),(588,p 0x98e738d1c318818c2)] ?_
  decide +kernel

theorem step83873 : Forces 13 101 10 [1,5,0,0,8,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144817⟩, step144818⟩, True.intro⟩, True.intro⟩, step144819⟩, step144820⟩, True.intro⟩, step144821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40363 : Forces 13 101 9 [1,5,0,0,8,4,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83873
  decide +kernel

theorem step144822 : Forces 13 101 11 [1,5,0,0,0,4,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step223329 : Forces 13 101 12 [1,5,10,0,0,4,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step386282 : Forces 13 101 14 [1,5,10,11,0,4,8,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step423394 : Forces 13 101 15 [1,5,10,11,13,4,8,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423395 : Forces 13 101 15 [1,5,10,11,13,4,8,14,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step423396 : Forces 13 101 15 [1,5,10,11,13,4,8,0,3,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step386283 : Forces 13 101 14 [1,5,10,11,13,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step423394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423395⟩, True.intro⟩, step423396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386284 : Forces 13 101 14 [1,5,10,11,0,4,8,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step386285 : Forces 13 101 14 [1,5,10,11,0,4,8,0,3,13,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316798 : Forces 13 101 13 [1,5,10,11,0,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386283⟩, True.intro⟩, True.intro⟩, step386284⟩, True.intro⟩, step386285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223330 : Forces 13 101 12 [1,5,10,11,0,4,8,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316798
  decide +kernel

theorem step223331 : Forces 13 101 12 [1,5,10,0,11,4,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step223332 : Forces 13 101 12 [1,5,10,0,0,4,8,11,3,0,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x32629229481e58841842082102),(1111,p 0x1529491a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step223333 : Forces 13 101 12 [1,5,10,0,0,4,8,0,3,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step144823 : Forces 13 101 11 [1,5,10,0,0,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223330⟩, step223331⟩, True.intro⟩, True.intro⟩, step223332⟩, True.intro⟩, step223333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223334 : Forces 13 101 12 [1,5,0,10,0,4,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step386286 : Forces 13 101 14 [1,5,11,10,0,4,8,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386287 : Forces 13 101 14 [1,5,11,10,13,4,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step386288 : Forces 13 101 14 [1,5,11,10,0,4,8,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386289 : Forces 13 101 14 [1,5,11,10,0,4,8,0,3,13,7,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step316799 : Forces 13 101 13 [1,5,11,10,0,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386287⟩, True.intro⟩, True.intro⟩, step386288⟩, True.intro⟩, step386289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223335 : Forces 13 101 12 [1,5,11,10,0,4,8,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316799
  decide +kernel

theorem step386290 : Forces 13 101 14 [1,5,0,10,11,4,8,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386291 : Forces 13 101 14 [1,5,13,10,11,4,8,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386292 : Forces 13 101 14 [1,5,0,10,11,4,8,13,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step386293 : Forces 13 101 14 [1,5,0,10,11,4,8,0,3,13,7,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step316800 : Forces 13 101 13 [1,5,0,10,11,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386292⟩, True.intro⟩, step386293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223336 : Forces 13 101 12 [1,5,0,10,11,4,8,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316800
  decide +kernel

theorem step223337 : Forces 13 101 12 [1,5,0,10,0,4,8,11,3,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step223338 : Forces 13 101 12 [1,5,0,10,0,4,8,0,3,11,7,2] [] Required := by
  refine priced 16 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x2a4a0e21061e314824418820c2),(1,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step144824 : Forces 13 101 11 [1,5,0,10,0,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223335⟩, True.intro⟩, step223336⟩, True.intro⟩, True.intro⟩, step223337⟩, True.intro⟩, step223338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223339 : Forces 13 101 12 [1,5,0,0,10,4,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386294 : Forces 13 101 14 [1,5,11,0,10,4,8,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440729 : Forces 13 101 16 [1,5,11,13,10,4,8,0,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440730 : Forces 13 101 16 [1,5,11,13,10,4,8,15,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step440731 : Forces 13 101 16 [1,5,11,13,10,4,8,0,3,15,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step423397 : Forces 13 101 15 [1,5,11,13,10,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step440729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440730⟩, True.intro⟩, step440731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386295 : Forces 13 101 14 [1,5,11,13,10,4,8,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step423397
  decide +kernel

theorem step386296 : Forces 13 101 14 [1,5,11,0,10,4,8,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386297 : Forces 13 101 14 [1,5,11,0,10,4,8,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316801 : Forces 13 101 13 [1,5,11,0,10,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386296⟩, True.intro⟩, step386297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223340 : Forces 13 101 12 [1,5,11,0,10,4,8,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316801
  decide +kernel

theorem step386298 : Forces 13 101 14 [1,5,0,11,10,4,8,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step440732 : Forces 13 101 16 [1,5,13,11,10,4,8,0,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440733 : Forces 13 101 16 [1,5,13,11,10,4,8,15,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step440734 : Forces 13 101 16 [1,5,13,11,10,4,8,0,3,15,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step423398 : Forces 13 101 15 [1,5,13,11,10,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step440732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440733⟩, True.intro⟩, step440734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386299 : Forces 13 101 14 [1,5,13,11,10,4,8,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step423398
  decide +kernel

theorem step386300 : Forces 13 101 14 [1,5,0,11,10,4,8,13,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step386301 : Forces 13 101 14 [1,5,0,11,10,4,8,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316802 : Forces 13 101 13 [1,5,0,11,10,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386300⟩, True.intro⟩, step386301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223341 : Forces 13 101 12 [1,5,0,11,10,4,8,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316802
  decide +kernel

theorem step223342 : Forces 13 101 12 [1,5,0,0,10,4,8,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223343 : Forces 13 101 12 [1,5,0,0,10,4,8,0,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144825 : Forces 13 101 11 [1,5,0,0,10,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223340⟩, step223341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223342⟩, True.intro⟩, step223343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144826 : Forces 13 101 11 [1,5,0,0,0,4,8,10,3,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step144827 : Forces 13 101 11 [1,5,0,0,0,4,8,0,3,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cd24418820c2),(1,p 0x26420e3cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step83874 : Forces 13 101 10 [1,5,0,0,0,4,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144823⟩, step144824⟩, step144825⟩, True.intro⟩, True.intro⟩, step144826⟩, True.intro⟩, step144827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40364 : Forces 13 101 9 [1,5,0,0,0,4,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83874
  decide +kernel

theorem step144828 : Forces 13 101 11 [1,5,0,0,0,4,0,8,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step316803 : Forces 13 101 13 [1,5,10,0,0,4,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step386302 : Forces 13 101 14 [1,5,10,12,0,4,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423399 : Forces 13 101 15 [1,5,10,12,13,4,0,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423400 : Forces 13 101 15 [1,5,10,12,13,4,14,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step423401 : Forces 13 101 15 [1,5,10,12,13,4,0,8,3,14,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step386303 : Forces 13 101 14 [1,5,10,12,13,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step423399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423400⟩, True.intro⟩, True.intro⟩, step423401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386304 : Forces 13 101 14 [1,5,10,12,0,4,13,8,3,0,7,2] [] Required := by
  refine collision 0 4 5 9 28 ?_
  decide +kernel

theorem step386305 : Forces 13 101 14 [1,5,10,12,0,4,0,8,3,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step316804 : Forces 13 101 13 [1,5,10,12,0,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386303⟩, True.intro⟩, step386304⟩, True.intro⟩, True.intro⟩, step386305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316805 : Forces 13 101 13 [1,5,10,0,12,4,0,8,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316806 : Forces 13 101 13 [1,5,10,0,0,4,12,8,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316807 : Forces 13 101 13 [1,5,10,0,0,4,0,8,3,12,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step223344 : Forces 13 101 12 [1,5,10,0,0,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step316803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316804⟩, step316805⟩, True.intro⟩, step316806⟩, True.intro⟩, True.intro⟩, step316807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144829 : Forces 13 101 11 [1,5,10,0,0,4,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step223344
  decide +kernel

theorem step316808 : Forces 13 101 13 [1,5,0,10,0,4,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step386306 : Forces 13 101 14 [1,5,12,10,0,4,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step386307 : Forces 13 101 14 [1,5,12,10,13,4,0,8,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step386308 : Forces 13 101 14 [1,5,12,10,0,4,13,8,3,0,7,2] [] Required := by
  refine collision 0 4 5 9 28 ?_
  decide +kernel

theorem step386309 : Forces 13 101 14 [1,5,12,10,0,4,0,8,3,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step316809 : Forces 13 101 13 [1,5,12,10,0,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386307⟩, True.intro⟩, step386308⟩, True.intro⟩, True.intro⟩, step386309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386310 : Forces 13 101 14 [1,5,0,10,12,4,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423402 : Forces 13 101 15 [1,5,13,10,12,4,0,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423403 : Forces 13 101 15 [1,5,13,10,12,4,14,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step423404 : Forces 13 101 15 [1,5,13,10,12,4,0,8,3,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step386311 : Forces 13 101 14 [1,5,13,10,12,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step423402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423403⟩, True.intro⟩, True.intro⟩, step423404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386312 : Forces 13 101 14 [1,5,0,10,12,4,13,8,3,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step386313 : Forces 13 101 14 [1,5,0,10,12,4,0,8,3,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step316810 : Forces 13 101 13 [1,5,0,10,12,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386312⟩, True.intro⟩, True.intro⟩, step386313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386314 : Forces 13 101 14 [1,5,0,10,0,4,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386315 : Forces 13 101 14 [1,5,13,10,0,4,12,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step386316 : Forces 13 101 14 [1,5,0,10,13,4,12,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step386317 : Forces 13 101 14 [1,5,0,10,0,4,12,8,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step316811 : Forces 13 101 13 [1,5,0,10,0,4,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386315⟩, True.intro⟩, step386316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316812 : Forces 13 101 13 [1,5,0,10,0,4,0,8,3,12,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step223345 : Forces 13 101 12 [1,5,0,10,0,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step316808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316809⟩, True.intro⟩, step316810⟩, True.intro⟩, step316811⟩, True.intro⟩, True.intro⟩, step316812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144830 : Forces 13 101 11 [1,5,0,10,0,4,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step223345
  decide +kernel

theorem step316813 : Forces 13 101 13 [1,5,0,0,10,4,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386318 : Forces 13 101 14 [1,5,12,0,10,4,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440735 : Forces 13 101 16 [1,5,12,13,10,4,0,8,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440736 : Forces 13 101 16 [1,5,12,13,10,4,15,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step440737 : Forces 13 101 16 [1,5,12,13,10,4,0,8,3,15,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step423405 : Forces 13 101 15 [1,5,12,13,10,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step440735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440736⟩, True.intro⟩, True.intro⟩, step440737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386319 : Forces 13 101 14 [1,5,12,13,10,4,0,8,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step423405
  decide +kernel

theorem step386320 : Forces 13 101 14 [1,5,12,0,10,4,13,8,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step386321 : Forces 13 101 14 [1,5,12,0,10,4,0,8,3,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step316814 : Forces 13 101 13 [1,5,12,0,10,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386319⟩, True.intro⟩, True.intro⟩, step386320⟩, True.intro⟩, True.intro⟩, step386321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386322 : Forces 13 101 14 [1,5,0,12,10,4,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386323 : Forces 13 101 14 [1,5,13,12,10,4,0,8,3,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386324 : Forces 13 101 14 [1,5,0,12,10,4,13,8,3,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step386325 : Forces 13 101 14 [1,5,0,12,10,4,0,8,3,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step316815 : Forces 13 101 13 [1,5,0,12,10,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386324⟩, True.intro⟩, True.intro⟩, step386325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316816 : Forces 13 101 13 [1,5,0,0,10,4,12,8,3,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0x326292314814a38f34518828c2),(172,p 0x19314918a40d2c418820c2)] ?_
  decide +kernel

theorem step316817 : Forces 13 101 13 [1,5,0,0,10,4,0,8,3,12,7,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c418820c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step223346 : Forces 13 101 12 [1,5,0,0,10,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step316813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316814⟩, step316815⟩, True.intro⟩, True.intro⟩, step316816⟩, True.intro⟩, True.intro⟩, step316817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144831 : Forces 13 101 11 [1,5,0,0,10,4,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step223346
  decide +kernel

theorem step144832 : Forces 13 101 11 [1,5,0,0,0,4,10,8,3,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step144833 : Forces 13 101 11 [1,5,0,0,0,4,0,8,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step83875 : Forces 13 101 10 [1,5,0,0,0,4,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step144828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144829⟩, step144830⟩, step144831⟩, True.intro⟩, step144832⟩, True.intro⟩, True.intro⟩, step144833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40365 : Forces 13 101 9 [1,5,0,0,0,4,0,8,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83875
  decide +kernel

theorem step40366 : Forces 13 101 9 [1,5,0,0,0,4,0,0,3,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step18208 : Forces 13 101 8 [1,5,0,0,0,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40361⟩, step40362⟩, step40363⟩, True.intro⟩, step40364⟩, step40365⟩, True.intro⟩, step40366⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
