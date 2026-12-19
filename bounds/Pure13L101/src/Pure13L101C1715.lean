import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90114 : Forces 13 101 10 [1,7,0,6,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step153210 : Forces 13 101 11 [1,7,9,6,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step153211 : Forces 13 101 11 [1,7,9,6,10,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step234394 : Forces 13 101 12 [1,7,9,6,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234395 : Forces 13 101 12 [1,7,9,6,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step329680 : Forces 13 101 13 [1,7,9,6,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329681 : Forces 13 101 13 [1,7,9,6,12,10,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step329682 : Forces 13 101 13 [1,7,9,6,0,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329683 : Forces 13 101 13 [1,7,9,6,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234396 : Forces 13 101 12 [1,7,9,6,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329681⟩, True.intro⟩, True.intro⟩, step329682⟩, True.intro⟩, step329683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234397 : Forces 13 101 12 [1,7,9,6,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step234398 : Forces 13 101 12 [1,7,9,6,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153212 : Forces 13 101 11 [1,7,9,6,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234395⟩, True.intro⟩, step234396⟩, step234397⟩, True.intro⟩, step234398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234399 : Forces 13 101 12 [1,7,9,6,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step234400 : Forces 13 101 12 [1,7,9,6,11,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step329684 : Forces 13 101 13 [1,7,9,6,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329685 : Forces 13 101 13 [1,7,9,6,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step329686 : Forces 13 101 13 [1,7,9,6,0,11,10,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329687 : Forces 13 101 13 [1,7,9,6,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234401 : Forces 13 101 12 [1,7,9,6,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329685⟩, True.intro⟩, True.intro⟩, step329686⟩, True.intro⟩, step329687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234402 : Forces 13 101 12 [1,7,9,6,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step234403 : Forces 13 101 12 [1,7,9,6,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153213 : Forces 13 101 11 [1,7,9,6,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234400⟩, step234401⟩, True.intro⟩, step234402⟩, True.intro⟩, step234403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234404 : Forces 13 101 12 [1,7,9,6,0,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step234405 : Forces 13 101 12 [1,7,9,6,11,0,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step329688 : Forces 13 101 13 [1,7,9,6,0,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329689 : Forces 13 101 13 [1,7,9,6,12,11,0,10,4,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step329690 : Forces 13 101 13 [1,7,9,6,0,11,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step329691 : Forces 13 101 13 [1,7,9,6,0,11,0,10,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234406 : Forces 13 101 12 [1,7,9,6,0,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329689⟩, True.intro⟩, step329690⟩, True.intro⟩, True.intro⟩, step329691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329692 : Forces 13 101 13 [1,7,9,6,0,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step394978 : Forces 13 101 14 [1,7,9,6,12,0,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394979 : Forces 13 101 14 [1,7,9,6,12,13,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step394980 : Forces 13 101 14 [1,7,9,6,12,0,11,10,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329693 : Forces 13 101 13 [1,7,9,6,12,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329694 : Forces 13 101 13 [1,7,9,6,0,12,11,10,4,0,3,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step329695 : Forces 13 101 13 [1,7,9,6,0,0,11,10,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234407 : Forces 13 101 12 [1,7,9,6,0,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329693⟩, step329694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234408 : Forces 13 101 12 [1,7,9,6,0,0,0,10,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153214 : Forces 13 101 11 [1,7,9,6,0,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234405⟩, step234406⟩, step234407⟩, True.intro⟩, True.intro⟩, step234408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153215 : Forces 13 101 11 [1,7,9,6,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90115 : Forces 13 101 10 [1,7,9,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153211⟩, step153212⟩, step153213⟩, step153214⟩, True.intro⟩, step153215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153216 : Forces 13 101 11 [1,7,0,6,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step153217 : Forces 13 101 11 [1,7,10,6,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step234409 : Forces 13 101 12 [1,7,0,6,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234410 : Forces 13 101 12 [1,7,11,6,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329696 : Forces 13 101 13 [1,7,0,6,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329697 : Forces 13 101 13 [1,7,12,6,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step394981 : Forces 13 101 14 [1,7,0,6,9,10,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394982 : Forces 13 101 14 [1,7,13,6,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step394983 : Forces 13 101 14 [1,7,0,6,9,10,11,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329698 : Forces 13 101 13 [1,7,0,6,9,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329699 : Forces 13 101 13 [1,7,0,6,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234411 : Forces 13 101 12 [1,7,0,6,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329698⟩, True.intro⟩, step329699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234412 : Forces 13 101 12 [1,7,0,6,9,10,0,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step234413 : Forces 13 101 12 [1,7,0,6,9,10,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step153218 : Forces 13 101 11 [1,7,0,6,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234411⟩, step234412⟩, True.intro⟩, step234413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234414 : Forces 13 101 12 [1,7,0,6,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step329700 : Forces 13 101 13 [1,7,11,6,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329701 : Forces 13 101 13 [1,7,11,6,9,12,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step329702 : Forces 13 101 13 [1,7,11,6,9,0,10,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step329703 : Forces 13 101 13 [1,7,11,6,9,0,10,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234415 : Forces 13 101 12 [1,7,11,6,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329701⟩, True.intro⟩, step329702⟩, True.intro⟩, step329703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329704 : Forces 13 101 13 [1,7,0,6,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329705 : Forces 13 101 13 [1,7,12,6,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step329706 : Forces 13 101 13 [1,7,0,6,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step329707 : Forces 13 101 13 [1,7,0,6,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234416 : Forces 13 101 12 [1,7,0,6,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329706⟩, True.intro⟩, step329707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234417 : Forces 13 101 12 [1,7,0,6,9,0,10,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step234418 : Forces 13 101 12 [1,7,0,6,9,0,10,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step153219 : Forces 13 101 11 [1,7,0,6,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234415⟩, True.intro⟩, True.intro⟩, step234416⟩, True.intro⟩, step234417⟩, True.intro⟩, step234418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234419 : Forces 13 101 12 [1,7,0,6,9,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step234420 : Forces 13 101 12 [1,7,11,6,9,0,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482698e62873103186)] ?_
  decide +kernel

theorem step329708 : Forces 13 101 13 [1,7,0,6,9,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329709 : Forces 13 101 13 [1,7,12,6,9,11,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step329710 : Forces 13 101 13 [1,7,0,6,9,11,12,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step329711 : Forces 13 101 13 [1,7,0,6,9,11,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234421 : Forces 13 101 12 [1,7,0,6,9,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329710⟩, True.intro⟩, True.intro⟩, step329711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329712 : Forces 13 101 13 [1,7,0,6,9,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329713 : Forces 13 101 13 [1,7,12,6,9,0,11,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step329714 : Forces 13 101 13 [1,7,0,6,9,12,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329715 : Forces 13 101 13 [1,7,0,6,9,0,11,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234422 : Forces 13 101 12 [1,7,0,6,9,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329713⟩, True.intro⟩, True.intro⟩, step329714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234423 : Forces 13 101 12 [1,7,0,6,9,0,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153220 : Forces 13 101 11 [1,7,0,6,9,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234420⟩, True.intro⟩, True.intro⟩, step234421⟩, step234422⟩, True.intro⟩, True.intro⟩, step234423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153221 : Forces 13 101 11 [1,7,0,6,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step90116 : Forces 13 101 10 [1,7,0,6,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153217⟩, True.intro⟩, True.intro⟩, step153218⟩, step153219⟩, step153220⟩, True.intro⟩, step153221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153222 : Forces 13 101 11 [1,7,0,6,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234424 : Forces 13 101 12 [1,7,10,6,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234425 : Forces 13 101 12 [1,7,10,6,11,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step329716 : Forces 13 101 13 [1,7,10,6,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329717 : Forces 13 101 13 [1,7,10,6,12,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329718 : Forces 13 101 13 [1,7,10,6,0,9,11,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329719 : Forces 13 101 13 [1,7,10,6,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234426 : Forces 13 101 12 [1,7,10,6,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329717⟩, True.intro⟩, True.intro⟩, step329718⟩, True.intro⟩, step329719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329720 : Forces 13 101 13 [1,7,10,6,0,9,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329721 : Forces 13 101 13 [1,7,10,6,12,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329722 : Forces 13 101 13 [1,7,10,6,0,9,12,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step329723 : Forces 13 101 13 [1,7,10,6,0,9,0,11,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234427 : Forces 13 101 12 [1,7,10,6,0,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329721⟩, True.intro⟩, step329722⟩, True.intro⟩, True.intro⟩, step329723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234428 : Forces 13 101 12 [1,7,10,6,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153223 : Forces 13 101 11 [1,7,10,6,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234425⟩, True.intro⟩, step234426⟩, step234427⟩, True.intro⟩, step234428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234429 : Forces 13 101 12 [1,7,0,6,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234430 : Forces 13 101 12 [1,7,11,6,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329724 : Forces 13 101 13 [1,7,0,6,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329725 : Forces 13 101 13 [1,7,12,6,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step329726 : Forces 13 101 13 [1,7,0,6,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step329727 : Forces 13 101 13 [1,7,0,6,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step234431 : Forces 13 101 12 [1,7,0,6,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329726⟩, True.intro⟩, step329727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329728 : Forces 13 101 13 [1,7,0,6,10,9,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329729 : Forces 13 101 13 [1,7,12,6,10,9,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step394984 : Forces 13 101 14 [1,7,0,6,10,9,12,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394985 : Forces 13 101 14 [1,7,13,6,10,9,12,11,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step394986 : Forces 13 101 14 [1,7,0,6,10,9,12,11,4,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step329730 : Forces 13 101 13 [1,7,0,6,10,9,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329731 : Forces 13 101 13 [1,7,0,6,10,9,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234432 : Forces 13 101 12 [1,7,0,6,10,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329730⟩, True.intro⟩, True.intro⟩, step329731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234433 : Forces 13 101 12 [1,7,0,6,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153224 : Forces 13 101 11 [1,7,0,6,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234431⟩, step234432⟩, True.intro⟩, step234433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234434 : Forces 13 101 12 [1,7,0,6,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234435 : Forces 13 101 12 [1,7,11,6,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329732 : Forces 13 101 13 [1,7,0,6,11,9,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329733 : Forces 13 101 13 [1,7,12,6,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step329734 : Forces 13 101 13 [1,7,0,6,11,9,10,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step329735 : Forces 13 101 13 [1,7,0,6,11,9,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234436 : Forces 13 101 12 [1,7,0,6,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329734⟩, True.intro⟩, step329735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329736 : Forces 13 101 13 [1,7,0,6,0,9,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329737 : Forces 13 101 13 [1,7,12,6,0,9,10,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step329738 : Forces 13 101 13 [1,7,0,6,12,9,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329739 : Forces 13 101 13 [1,7,0,6,0,9,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234437 : Forces 13 101 12 [1,7,0,6,0,9,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329737⟩, True.intro⟩, step329738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234438 : Forces 13 101 12 [1,7,0,6,0,9,10,0,4,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x324a0e21061e39482c418820c2),(1,p 0x1321071a314824318818c2)] ?_
  decide +kernel

theorem step153225 : Forces 13 101 11 [1,7,0,6,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234435⟩, True.intro⟩, step234436⟩, True.intro⟩, True.intro⟩, step234437⟩, True.intro⟩, step234438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234439 : Forces 13 101 12 [1,7,0,6,0,9,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329740 : Forces 13 101 13 [1,7,11,6,0,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329741 : Forces 13 101 13 [1,7,11,6,12,9,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step394987 : Forces 13 101 14 [1,7,11,6,0,9,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step394988 : Forces 13 101 14 [1,7,11,6,13,9,12,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step394989 : Forces 13 101 14 [1,7,11,6,0,9,12,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step329742 : Forces 13 101 13 [1,7,11,6,0,9,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329743 : Forces 13 101 13 [1,7,11,6,0,9,0,10,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234440 : Forces 13 101 12 [1,7,11,6,0,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329741⟩, True.intro⟩, step329742⟩, True.intro⟩, True.intro⟩, step329743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329744 : Forces 13 101 13 [1,7,0,6,11,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329745 : Forces 13 101 13 [1,7,12,6,11,9,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step329746 : Forces 13 101 13 [1,7,0,6,11,9,12,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step329747 : Forces 13 101 13 [1,7,0,6,11,9,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234441 : Forces 13 101 12 [1,7,0,6,11,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329746⟩, True.intro⟩, True.intro⟩, step329747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329748 : Forces 13 101 13 [1,7,0,6,0,9,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329749 : Forces 13 101 13 [1,7,12,6,0,9,11,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step329750 : Forces 13 101 13 [1,7,0,6,12,9,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329751 : Forces 13 101 13 [1,7,0,6,0,9,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step234442 : Forces 13 101 12 [1,7,0,6,0,9,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329749⟩, True.intro⟩, step329750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234443 : Forces 13 101 12 [1,7,0,6,0,9,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153226 : Forces 13 101 11 [1,7,0,6,0,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234440⟩, True.intro⟩, step234441⟩, True.intro⟩, step234442⟩, True.intro⟩, True.intro⟩, step234443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153227 : Forces 13 101 11 [1,7,0,6,0,9,0,0,4,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step90117 : Forces 13 101 10 [1,7,0,6,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153223⟩, True.intro⟩, step153224⟩, True.intro⟩, step153225⟩, step153226⟩, True.intro⟩, step153227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153228 : Forces 13 101 11 [1,7,0,6,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step234444 : Forces 13 101 12 [1,7,10,6,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step234445 : Forces 13 101 12 [1,7,10,6,11,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step329752 : Forces 13 101 13 [1,7,10,6,0,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329753 : Forces 13 101 13 [1,7,10,6,12,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step329754 : Forces 13 101 13 [1,7,10,6,0,11,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329755 : Forces 13 101 13 [1,7,10,6,0,11,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234446 : Forces 13 101 12 [1,7,10,6,0,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329753⟩, True.intro⟩, True.intro⟩, step329754⟩, True.intro⟩, step329755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234447 : Forces 13 101 12 [1,7,10,6,0,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step234448 : Forces 13 101 12 [1,7,10,6,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153229 : Forces 13 101 11 [1,7,10,6,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234445⟩, step234446⟩, True.intro⟩, step234447⟩, True.intro⟩, step234448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234449 : Forces 13 101 12 [1,7,0,6,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step329756 : Forces 13 101 13 [1,7,11,6,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394990 : Forces 13 101 14 [1,7,11,6,10,12,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394991 : Forces 13 101 14 [1,7,11,6,10,12,9,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step394992 : Forces 13 101 14 [1,7,11,6,10,12,9,0,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step329757 : Forces 13 101 13 [1,7,11,6,10,12,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394991⟩, True.intro⟩, step394992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329758 : Forces 13 101 13 [1,7,11,6,10,0,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step329759 : Forces 13 101 13 [1,7,11,6,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234450 : Forces 13 101 12 [1,7,11,6,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329757⟩, True.intro⟩, step329758⟩, True.intro⟩, step329759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329760 : Forces 13 101 13 [1,7,0,6,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329761 : Forces 13 101 13 [1,7,12,6,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step329762 : Forces 13 101 13 [1,7,0,6,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step329763 : Forces 13 101 13 [1,7,0,6,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step234451 : Forces 13 101 12 [1,7,0,6,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329762⟩, True.intro⟩, step329763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329764 : Forces 13 101 13 [1,7,0,6,10,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329765 : Forces 13 101 13 [1,7,12,6,10,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step394993 : Forces 13 101 14 [1,7,0,6,10,12,9,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394994 : Forces 13 101 14 [1,7,13,6,10,12,9,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step394995 : Forces 13 101 14 [1,7,0,6,10,12,9,11,4,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step329766 : Forces 13 101 13 [1,7,0,6,10,12,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329767 : Forces 13 101 13 [1,7,0,6,10,0,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234452 : Forces 13 101 12 [1,7,0,6,10,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329765⟩, True.intro⟩, True.intro⟩, step329766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234453 : Forces 13 101 12 [1,7,0,6,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153230 : Forces 13 101 11 [1,7,0,6,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234450⟩, True.intro⟩, True.intro⟩, step234451⟩, True.intro⟩, step234452⟩, True.intro⟩, step234453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234454 : Forces 13 101 12 [1,7,0,6,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234455 : Forces 13 101 12 [1,7,11,6,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329768 : Forces 13 101 13 [1,7,0,6,11,10,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329769 : Forces 13 101 13 [1,7,12,6,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step329770 : Forces 13 101 13 [1,7,0,6,11,10,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329771 : Forces 13 101 13 [1,7,0,6,11,10,9,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234456 : Forces 13 101 12 [1,7,0,6,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329770⟩, True.intro⟩, step329771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329772 : Forces 13 101 13 [1,7,0,6,0,10,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329773 : Forces 13 101 13 [1,7,12,6,0,10,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step394996 : Forces 13 101 14 [1,7,0,6,12,10,9,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394997 : Forces 13 101 14 [1,7,13,6,12,10,9,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step394998 : Forces 13 101 14 [1,7,0,6,12,10,9,11,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329774 : Forces 13 101 13 [1,7,0,6,12,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329775 : Forces 13 101 13 [1,7,0,6,0,10,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234457 : Forces 13 101 12 [1,7,0,6,0,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329773⟩, True.intro⟩, step329774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234458 : Forces 13 101 12 [1,7,0,6,0,10,9,0,4,11,3,2] [] Required := by
  refine priced 10000 [(294,p 0x32520e25061e39482c418820c2),(1765,p 0x1321071a294824318818c2),(882,p 0x4a1034529018c6)] ?_
  decide +kernel

theorem step153231 : Forces 13 101 11 [1,7,0,6,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234455⟩, True.intro⟩, step234456⟩, True.intro⟩, True.intro⟩, step234457⟩, True.intro⟩, step234458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234459 : Forces 13 101 12 [1,7,0,6,0,0,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234460 : Forces 13 101 12 [1,7,11,6,0,0,9,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step329776 : Forces 13 101 13 [1,7,0,6,11,0,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329777 : Forces 13 101 13 [1,7,12,6,11,0,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step329778 : Forces 13 101 13 [1,7,0,6,11,12,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step329779 : Forces 13 101 13 [1,7,0,6,11,0,9,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234461 : Forces 13 101 12 [1,7,0,6,11,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329777⟩, True.intro⟩, True.intro⟩, step329778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329780 : Forces 13 101 13 [1,7,0,6,0,11,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329781 : Forces 13 101 13 [1,7,12,6,0,11,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step329782 : Forces 13 101 13 [1,7,0,6,12,11,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step329783 : Forces 13 101 13 [1,7,0,6,0,11,9,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step234462 : Forces 13 101 12 [1,7,0,6,0,11,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329781⟩, True.intro⟩, step329782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234463 : Forces 13 101 12 [1,7,0,6,0,0,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153232 : Forces 13 101 11 [1,7,0,6,0,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234460⟩, True.intro⟩, step234461⟩, step234462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153233 : Forces 13 101 11 [1,7,0,6,0,0,9,0,4,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step90118 : Forces 13 101 10 [1,7,0,6,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153229⟩, True.intro⟩, step153230⟩, step153231⟩, True.intro⟩, step153232⟩, True.intro⟩, step153233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153234 : Forces 13 101 11 [1,7,0,6,0,0,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step234464 : Forces 13 101 12 [1,7,10,6,0,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step234465 : Forces 13 101 12 [1,7,10,6,11,0,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step329784 : Forces 13 101 13 [1,7,10,6,0,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329785 : Forces 13 101 13 [1,7,10,6,12,11,0,9,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step329786 : Forces 13 101 13 [1,7,10,6,0,11,12,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step329787 : Forces 13 101 13 [1,7,10,6,0,11,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234466 : Forces 13 101 12 [1,7,10,6,0,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329785⟩, True.intro⟩, step329786⟩, True.intro⟩, True.intro⟩, step329787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234467 : Forces 13 101 12 [1,7,10,6,0,0,11,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step234468 : Forces 13 101 12 [1,7,10,6,0,0,0,9,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153235 : Forces 13 101 11 [1,7,10,6,0,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234465⟩, step234466⟩, step234467⟩, True.intro⟩, True.intro⟩, step234468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234469 : Forces 13 101 12 [1,7,0,6,10,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step329788 : Forces 13 101 13 [1,7,11,6,10,0,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step329789 : Forces 13 101 13 [1,7,11,6,10,12,0,9,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step329790 : Forces 13 101 13 [1,7,11,6,10,0,12,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329791 : Forces 13 101 13 [1,7,11,6,10,0,0,9,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234470 : Forces 13 101 12 [1,7,11,6,10,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329789⟩, step329790⟩, True.intro⟩, True.intro⟩, step329791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329792 : Forces 13 101 13 [1,7,0,6,10,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329793 : Forces 13 101 13 [1,7,12,6,10,11,0,9,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step329794 : Forces 13 101 13 [1,7,0,6,10,11,12,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329795 : Forces 13 101 13 [1,7,0,6,10,11,0,9,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step234471 : Forces 13 101 12 [1,7,0,6,10,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329794⟩, True.intro⟩, True.intro⟩, step329795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329796 : Forces 13 101 13 [1,7,0,6,10,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329797 : Forces 13 101 13 [1,7,12,6,10,0,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step428627 : Forces 13 101 15 [1,7,0,6,10,12,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428628 : Forces 13 101 15 [1,7,14,6,10,12,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step428629 : Forces 13 101 15 [1,7,0,6,10,12,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step394999 : Forces 13 101 14 [1,7,0,6,10,12,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329798 : Forces 13 101 13 [1,7,0,6,10,12,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394999
  decide +kernel

theorem step329799 : Forces 13 101 13 [1,7,0,6,10,0,11,9,4,12,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step234472 : Forces 13 101 12 [1,7,0,6,10,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329797⟩, True.intro⟩, True.intro⟩, step329798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234473 : Forces 13 101 12 [1,7,0,6,10,0,0,9,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153236 : Forces 13 101 11 [1,7,0,6,10,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234470⟩, True.intro⟩, True.intro⟩, step234471⟩, step234472⟩, True.intro⟩, True.intro⟩, step234473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234474 : Forces 13 101 12 [1,7,0,6,0,10,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329800 : Forces 13 101 13 [1,7,11,6,0,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329801 : Forces 13 101 13 [1,7,11,6,12,10,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step329802 : Forces 13 101 13 [1,7,11,6,0,10,12,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329803 : Forces 13 101 13 [1,7,11,6,0,10,0,9,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234475 : Forces 13 101 12 [1,7,11,6,0,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329801⟩, True.intro⟩, step329802⟩, True.intro⟩, True.intro⟩, step329803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329804 : Forces 13 101 13 [1,7,0,6,11,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428630 : Forces 13 101 15 [1,7,12,6,11,10,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428631 : Forces 13 101 15 [1,7,12,6,11,10,14,9,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428632 : Forces 13 101 15 [1,7,12,6,11,10,0,9,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395000 : Forces 13 101 14 [1,7,12,6,11,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428631⟩, True.intro⟩, True.intro⟩, step428632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329805 : Forces 13 101 13 [1,7,12,6,11,10,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395000
  decide +kernel

theorem step329806 : Forces 13 101 13 [1,7,0,6,11,10,12,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329807 : Forces 13 101 13 [1,7,0,6,11,10,0,9,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234476 : Forces 13 101 12 [1,7,0,6,11,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329806⟩, True.intro⟩, True.intro⟩, step329807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329808 : Forces 13 101 13 [1,7,0,6,0,10,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329809 : Forces 13 101 13 [1,7,12,6,0,10,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step428633 : Forces 13 101 15 [1,7,0,6,12,10,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428634 : Forces 13 101 15 [1,7,14,6,12,10,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step428635 : Forces 13 101 15 [1,7,0,6,12,10,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step395001 : Forces 13 101 14 [1,7,0,6,12,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329810 : Forces 13 101 13 [1,7,0,6,12,10,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395001
  decide +kernel

theorem step329811 : Forces 13 101 13 [1,7,0,6,0,10,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234477 : Forces 13 101 12 [1,7,0,6,0,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329809⟩, True.intro⟩, step329810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234478 : Forces 13 101 12 [1,7,0,6,0,10,0,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153237 : Forces 13 101 11 [1,7,0,6,0,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234475⟩, True.intro⟩, step234476⟩, True.intro⟩, step234477⟩, True.intro⟩, True.intro⟩, step234478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234479 : Forces 13 101 12 [1,7,0,6,0,0,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234480 : Forces 13 101 12 [1,7,11,6,0,0,10,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step329812 : Forces 13 101 13 [1,7,0,6,11,0,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329813 : Forces 13 101 13 [1,7,12,6,11,0,10,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step329814 : Forces 13 101 13 [1,7,0,6,11,12,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step329815 : Forces 13 101 13 [1,7,0,6,11,0,10,9,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234481 : Forces 13 101 12 [1,7,0,6,11,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329813⟩, True.intro⟩, True.intro⟩, step329814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329816 : Forces 13 101 13 [1,7,0,6,0,11,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329817 : Forces 13 101 13 [1,7,12,6,0,11,10,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step329818 : Forces 13 101 13 [1,7,0,6,12,11,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step329819 : Forces 13 101 13 [1,7,0,6,0,11,10,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234482 : Forces 13 101 12 [1,7,0,6,0,11,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329817⟩, True.intro⟩, step329818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234483 : Forces 13 101 12 [1,7,0,6,0,0,10,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step153238 : Forces 13 101 11 [1,7,0,6,0,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234480⟩, True.intro⟩, step234481⟩, step234482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153239 : Forces 13 101 11 [1,7,0,6,0,0,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90119 : Forces 13 101 10 [1,7,0,6,0,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153235⟩, True.intro⟩, step153236⟩, step153237⟩, step153238⟩, True.intro⟩, True.intro⟩, step153239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90120 : Forces 13 101 10 [1,7,0,6,0,0,0,0,4,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0xca689e31482c418820c2),(1053,p 0x9a279a314824418820c2),(2632,p 0x2279a294a)] ?_
  decide +kernel

theorem step43340 : Forces 13 101 9 [1,7,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90115⟩, True.intro⟩, step90116⟩, step90117⟩, step90118⟩, step90119⟩, True.intro⟩, step90120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19368 : Forces 13 101 8 [1,7,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43340
  decide +kernel

end Pure13L101
