import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72670 : Forces 13 101 10 [1,3,0,8,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step72671 : Forces 13 101 10 [1,3,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x64a5249a279a2948),(1,p 0x2279a294a)] ?_
  decide +kernel

theorem step132178 : Forces 13 101 11 [1,3,0,8,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step132179 : Forces 13 101 11 [1,3,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step208403 : Forces 13 101 12 [1,3,0,8,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step208404 : Forces 13 101 12 [1,3,11,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step300702 : Forces 13 101 13 [1,3,0,8,9,10,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375706 : Forces 13 101 14 [1,3,12,8,9,10,11,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375707 : Forces 13 101 14 [1,3,12,8,9,10,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step375708 : Forces 13 101 14 [1,3,12,8,9,10,11,0,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step300703 : Forces 13 101 13 [1,3,12,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375707⟩, True.intro⟩, step375708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375709 : Forces 13 101 14 [1,3,0,8,9,10,11,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375710 : Forces 13 101 14 [1,3,13,8,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step375711 : Forces 13 101 14 [1,3,0,8,9,10,11,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step300704 : Forces 13 101 13 [1,3,0,8,9,10,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300705 : Forces 13 101 13 [1,3,0,8,9,10,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208405 : Forces 13 101 12 [1,3,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300704⟩, True.intro⟩, step300705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208406 : Forces 13 101 12 [1,3,0,8,9,10,0,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208407 : Forces 13 101 12 [1,3,0,8,9,10,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step132180 : Forces 13 101 11 [1,3,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208405⟩, step208406⟩, True.intro⟩, step208407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208408 : Forces 13 101 12 [1,3,0,8,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step208409 : Forces 13 101 12 [1,3,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step300706 : Forces 13 101 13 [1,3,0,8,9,11,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step300707 : Forces 13 101 13 [1,3,12,8,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step300708 : Forces 13 101 13 [1,3,0,8,9,11,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300709 : Forces 13 101 13 [1,3,0,8,9,11,10,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208410 : Forces 13 101 12 [1,3,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300708⟩, True.intro⟩, step300709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208411 : Forces 13 101 12 [1,3,0,8,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208412 : Forces 13 101 12 [1,3,0,8,9,0,10,0,6,11,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step132181 : Forces 13 101 11 [1,3,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208409⟩, True.intro⟩, True.intro⟩, step208410⟩, True.intro⟩, step208411⟩, True.intro⟩, step208412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208413 : Forces 13 101 12 [1,3,0,8,9,0,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208414 : Forces 13 101 12 [1,3,11,8,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x19314914a4134473143188),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step300710 : Forces 13 101 13 [1,3,0,8,9,11,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300711 : Forces 13 101 13 [1,3,12,8,9,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300712 : Forces 13 101 13 [1,3,0,8,9,11,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300713 : Forces 13 101 13 [1,3,0,8,9,11,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208415 : Forces 13 101 12 [1,3,0,8,9,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300712⟩, True.intro⟩, True.intro⟩, step300713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300714 : Forces 13 101 13 [1,3,0,8,9,0,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300715 : Forces 13 101 13 [1,3,12,8,9,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300716 : Forces 13 101 13 [1,3,0,8,9,12,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step300717 : Forces 13 101 13 [1,3,0,8,9,0,11,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208416 : Forces 13 101 12 [1,3,0,8,9,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300715⟩, True.intro⟩, True.intro⟩, step300716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208417 : Forces 13 101 12 [1,3,0,8,9,0,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132182 : Forces 13 101 11 [1,3,0,8,9,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208414⟩, True.intro⟩, True.intro⟩, step208415⟩, step208416⟩, True.intro⟩, True.intro⟩, step208417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132183 : Forces 13 101 11 [1,3,0,8,9,0,0,0,6,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72672 : Forces 13 101 10 [1,3,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132179⟩, True.intro⟩, True.intro⟩, step132180⟩, step132181⟩, step132182⟩, True.intro⟩, step132183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132184 : Forces 13 101 11 [1,3,0,8,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208418 : Forces 13 101 12 [1,3,10,8,0,9,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step208419 : Forces 13 101 12 [1,3,10,8,11,9,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step300718 : Forces 13 101 13 [1,3,10,8,0,9,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step300719 : Forces 13 101 13 [1,3,10,8,12,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300720 : Forces 13 101 13 [1,3,10,8,0,9,11,12,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step300721 : Forces 13 101 13 [1,3,10,8,0,9,11,0,6,12,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step208420 : Forces 13 101 12 [1,3,10,8,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300719⟩, True.intro⟩, True.intro⟩, step300720⟩, True.intro⟩, step300721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300722 : Forces 13 101 13 [1,3,10,8,0,9,0,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step300723 : Forces 13 101 13 [1,3,10,8,12,9,0,11,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step300724 : Forces 13 101 13 [1,3,10,8,0,9,12,11,6,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step300725 : Forces 13 101 13 [1,3,10,8,0,9,0,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208421 : Forces 13 101 12 [1,3,10,8,0,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300723⟩, True.intro⟩, step300724⟩, True.intro⟩, True.intro⟩, step300725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208422 : Forces 13 101 12 [1,3,10,8,0,9,0,0,6,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step132185 : Forces 13 101 11 [1,3,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208419⟩, True.intro⟩, step208420⟩, step208421⟩, True.intro⟩, step208422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208423 : Forces 13 101 12 [1,3,0,8,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step208424 : Forces 13 101 12 [1,3,11,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step300726 : Forces 13 101 13 [1,3,0,8,10,9,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step300727 : Forces 13 101 13 [1,3,12,8,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step300728 : Forces 13 101 13 [1,3,0,8,10,9,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300729 : Forces 13 101 13 [1,3,0,8,10,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208425 : Forces 13 101 12 [1,3,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300728⟩, True.intro⟩, step300729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300730 : Forces 13 101 13 [1,3,0,8,10,9,0,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375712 : Forces 13 101 14 [1,3,12,8,10,9,0,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375713 : Forces 13 101 14 [1,3,12,8,10,9,13,11,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step375714 : Forces 13 101 14 [1,3,12,8,10,9,0,11,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step300731 : Forces 13 101 13 [1,3,12,8,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375713⟩, True.intro⟩, True.intro⟩, step375714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375715 : Forces 13 101 14 [1,3,0,8,10,9,12,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375716 : Forces 13 101 14 [1,3,13,8,10,9,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375717 : Forces 13 101 14 [1,3,0,8,10,9,12,11,6,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step300732 : Forces 13 101 13 [1,3,0,8,10,9,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300733 : Forces 13 101 13 [1,3,0,8,10,9,0,11,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208426 : Forces 13 101 12 [1,3,0,8,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300732⟩, True.intro⟩, True.intro⟩, step300733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208427 : Forces 13 101 12 [1,3,0,8,10,9,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132186 : Forces 13 101 11 [1,3,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208425⟩, step208426⟩, True.intro⟩, step208427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208428 : Forces 13 101 12 [1,3,0,8,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step208429 : Forces 13 101 12 [1,3,11,8,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step208430 : Forces 13 101 12 [1,3,0,8,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300734 : Forces 13 101 13 [1,3,0,8,0,9,10,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step375718 : Forces 13 101 14 [1,3,12,8,0,9,10,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step375719 : Forces 13 101 14 [1,3,12,8,13,9,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step375720 : Forces 13 101 14 [1,3,12,8,0,9,10,11,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step300735 : Forces 13 101 13 [1,3,12,8,0,9,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300736 : Forces 13 101 13 [1,3,0,8,12,9,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step300737 : Forces 13 101 13 [1,3,0,8,0,9,10,11,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208431 : Forces 13 101 12 [1,3,0,8,0,9,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300735⟩, True.intro⟩, step300736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300738 : Forces 13 101 13 [1,3,0,8,0,9,10,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300739 : Forces 13 101 13 [1,3,12,8,0,9,10,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375721 : Forces 13 101 14 [1,3,0,8,12,9,10,0,6,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375722 : Forces 13 101 14 [1,3,13,8,12,9,10,0,6,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375723 : Forces 13 101 14 [1,3,0,8,12,9,10,13,6,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step300740 : Forces 13 101 13 [1,3,0,8,12,9,10,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step375721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300741 : Forces 13 101 13 [1,3,0,8,0,9,10,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208432 : Forces 13 101 12 [1,3,0,8,0,9,10,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step300738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300739⟩, True.intro⟩, step300740⟩, True.intro⟩, True.intro⟩, step300741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132187 : Forces 13 101 11 [1,3,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208429⟩, True.intro⟩, step208430⟩, True.intro⟩, True.intro⟩, step208431⟩, True.intro⟩, step208432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208433 : Forces 13 101 12 [1,3,0,8,0,9,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300742 : Forces 13 101 13 [1,3,11,8,0,9,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step375724 : Forces 13 101 14 [1,3,11,8,12,9,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375725 : Forces 13 101 14 [1,3,11,8,12,9,13,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375726 : Forces 13 101 14 [1,3,11,8,12,9,0,10,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300743 : Forces 13 101 13 [1,3,11,8,12,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375725⟩, True.intro⟩, True.intro⟩, step375726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300744 : Forces 13 101 13 [1,3,11,8,0,9,12,10,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step300745 : Forces 13 101 13 [1,3,11,8,0,9,0,10,6,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step208434 : Forces 13 101 12 [1,3,11,8,0,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300743⟩, True.intro⟩, step300744⟩, True.intro⟩, True.intro⟩, step300745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300746 : Forces 13 101 13 [1,3,0,8,11,9,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300747 : Forces 13 101 13 [1,3,12,8,11,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300748 : Forces 13 101 13 [1,3,0,8,11,9,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300749 : Forces 13 101 13 [1,3,0,8,11,9,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208435 : Forces 13 101 12 [1,3,0,8,11,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300748⟩, True.intro⟩, True.intro⟩, step300749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300750 : Forces 13 101 13 [1,3,0,8,0,9,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300751 : Forces 13 101 13 [1,3,12,8,0,9,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300752 : Forces 13 101 13 [1,3,0,8,12,9,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step375727 : Forces 13 101 14 [1,3,0,8,0,9,11,10,6,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375728 : Forces 13 101 14 [1,3,13,8,0,9,11,10,6,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375729 : Forces 13 101 14 [1,3,0,8,13,9,11,10,6,12,5,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step300753 : Forces 13 101 13 [1,3,0,8,0,9,11,10,6,12,5,2] [] Required := by
  refine splitGap ?_ step375727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375728⟩, True.intro⟩, step375729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208436 : Forces 13 101 12 [1,3,0,8,0,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300751⟩, True.intro⟩, step300752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208437 : Forces 13 101 12 [1,3,0,8,0,9,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132188 : Forces 13 101 11 [1,3,0,8,0,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208434⟩, True.intro⟩, step208435⟩, True.intro⟩, step208436⟩, True.intro⟩, True.intro⟩, step208437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208438 : Forces 13 101 12 [1,3,0,8,0,9,0,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208439 : Forces 13 101 12 [1,3,11,8,0,9,0,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300754 : Forces 13 101 13 [1,3,0,8,11,9,0,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step300755 : Forces 13 101 13 [1,3,12,8,11,9,0,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300756 : Forces 13 101 13 [1,3,0,8,11,9,12,0,6,10,5,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step300757 : Forces 13 101 13 [1,3,0,8,11,9,0,12,6,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step208440 : Forces 13 101 12 [1,3,0,8,11,9,0,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step300754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300756⟩, step300757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300758 : Forces 13 101 13 [1,3,0,8,0,9,11,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300759 : Forces 13 101 13 [1,3,12,8,0,9,11,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300760 : Forces 13 101 13 [1,3,0,8,12,9,11,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step300761 : Forces 13 101 13 [1,3,0,8,0,9,11,12,6,10,5,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step208441 : Forces 13 101 12 [1,3,0,8,0,9,11,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step300758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300759⟩, True.intro⟩, step300760⟩, True.intro⟩, True.intro⟩, step300761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208442 : Forces 13 101 12 [1,3,0,8,0,9,0,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132189 : Forces 13 101 11 [1,3,0,8,0,9,0,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step208438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208439⟩, True.intro⟩, step208440⟩, True.intro⟩, step208441⟩, step208442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72673 : Forces 13 101 10 [1,3,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132185⟩, True.intro⟩, step132186⟩, True.intro⟩, step132187⟩, step132188⟩, True.intro⟩, step132189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132190 : Forces 13 101 11 [1,3,0,8,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step208443 : Forces 13 101 12 [1,3,10,8,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step208444 : Forces 13 101 12 [1,3,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step300762 : Forces 13 101 13 [1,3,10,8,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step300763 : Forces 13 101 13 [1,3,10,8,12,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300764 : Forces 13 101 13 [1,3,10,8,0,11,9,12,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step300765 : Forces 13 101 13 [1,3,10,8,0,11,9,0,6,12,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step208445 : Forces 13 101 12 [1,3,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300763⟩, True.intro⟩, True.intro⟩, step300764⟩, True.intro⟩, step300765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208446 : Forces 13 101 12 [1,3,10,8,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x64a52479a2948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step208447 : Forces 13 101 12 [1,3,10,8,0,0,9,0,6,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step132191 : Forces 13 101 11 [1,3,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208444⟩, step208445⟩, True.intro⟩, step208446⟩, True.intro⟩, step208447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208448 : Forces 13 101 12 [1,3,0,8,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300766 : Forces 13 101 13 [1,3,11,8,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step300767 : Forces 13 101 13 [1,3,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step300768 : Forces 13 101 13 [1,3,11,8,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300769 : Forces 13 101 13 [1,3,11,8,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step208449 : Forces 13 101 12 [1,3,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300767⟩, True.intro⟩, step300768⟩, True.intro⟩, step300769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300770 : Forces 13 101 13 [1,3,0,8,10,11,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step300771 : Forces 13 101 13 [1,3,12,8,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step300772 : Forces 13 101 13 [1,3,0,8,10,11,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300773 : Forces 13 101 13 [1,3,0,8,10,11,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step208450 : Forces 13 101 12 [1,3,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300772⟩, True.intro⟩, step300773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300774 : Forces 13 101 13 [1,3,0,8,10,0,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300775 : Forces 13 101 13 [1,3,12,8,10,0,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step375730 : Forces 13 101 14 [1,3,0,8,10,12,9,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375731 : Forces 13 101 14 [1,3,13,8,10,12,9,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375732 : Forces 13 101 14 [1,3,0,8,10,12,9,11,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step300776 : Forces 13 101 13 [1,3,0,8,10,12,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300777 : Forces 13 101 13 [1,3,0,8,10,0,9,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208451 : Forces 13 101 12 [1,3,0,8,10,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300775⟩, True.intro⟩, True.intro⟩, step300776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208452 : Forces 13 101 12 [1,3,0,8,10,0,9,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132192 : Forces 13 101 11 [1,3,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208449⟩, True.intro⟩, True.intro⟩, step208450⟩, True.intro⟩, step208451⟩, True.intro⟩, step208452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208453 : Forces 13 101 12 [1,3,0,8,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step208454 : Forces 13 101 12 [1,3,11,8,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step208455 : Forces 13 101 12 [1,3,0,8,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300778 : Forces 13 101 13 [1,3,0,8,0,10,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300779 : Forces 13 101 13 [1,3,12,8,0,10,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step300780 : Forces 13 101 13 [1,3,0,8,12,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step300781 : Forces 13 101 13 [1,3,0,8,0,10,9,11,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208456 : Forces 13 101 12 [1,3,0,8,0,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300779⟩, True.intro⟩, step300780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300782 : Forces 13 101 13 [1,3,0,8,0,10,9,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300783 : Forces 13 101 13 [1,3,12,8,0,10,9,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step300784 : Forces 13 101 13 [1,3,0,8,12,10,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step300785 : Forces 13 101 13 [1,3,0,8,0,10,9,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208457 : Forces 13 101 12 [1,3,0,8,0,10,9,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step300782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300783⟩, True.intro⟩, step300784⟩, True.intro⟩, True.intro⟩, step300785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132193 : Forces 13 101 11 [1,3,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208454⟩, True.intro⟩, step208455⟩, True.intro⟩, True.intro⟩, step208456⟩, True.intro⟩, step208457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208458 : Forces 13 101 12 [1,3,0,8,0,0,9,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208459 : Forces 13 101 12 [1,3,11,8,0,0,9,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step208460 : Forces 13 101 12 [1,3,0,8,11,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step300786 : Forces 13 101 13 [1,3,0,8,0,11,9,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300787 : Forces 13 101 13 [1,3,12,8,0,11,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300788 : Forces 13 101 13 [1,3,0,8,12,11,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300789 : Forces 13 101 13 [1,3,0,8,0,11,9,10,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208461 : Forces 13 101 12 [1,3,0,8,0,11,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300787⟩, True.intro⟩, step300788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208462 : Forces 13 101 12 [1,3,0,8,0,0,9,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132194 : Forces 13 101 11 [1,3,0,8,0,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208459⟩, True.intro⟩, step208460⟩, step208461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208463 : Forces 13 101 12 [1,3,0,8,0,0,9,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step208464 : Forces 13 101 12 [1,3,11,8,0,0,9,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300790 : Forces 13 101 13 [1,3,0,8,11,0,9,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300791 : Forces 13 101 13 [1,3,12,8,11,0,9,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300792 : Forces 13 101 13 [1,3,0,8,11,12,9,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step300793 : Forces 13 101 13 [1,3,0,8,11,0,9,12,6,10,5,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step208465 : Forces 13 101 12 [1,3,0,8,11,0,9,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step300790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300791⟩, True.intro⟩, True.intro⟩, step300792⟩, True.intro⟩, step300793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300794 : Forces 13 101 13 [1,3,0,8,0,11,9,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300795 : Forces 13 101 13 [1,3,12,8,0,11,9,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300796 : Forces 13 101 13 [1,3,0,8,12,11,9,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step300797 : Forces 13 101 13 [1,3,0,8,0,11,9,12,6,10,5,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step208466 : Forces 13 101 12 [1,3,0,8,0,11,9,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step300794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300795⟩, True.intro⟩, step300796⟩, True.intro⟩, True.intro⟩, step300797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208467 : Forces 13 101 12 [1,3,0,8,0,0,9,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132195 : Forces 13 101 11 [1,3,0,8,0,0,9,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step208463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208464⟩, True.intro⟩, step208465⟩, step208466⟩, True.intro⟩, step208467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72674 : Forces 13 101 10 [1,3,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132191⟩, True.intro⟩, step132192⟩, step132193⟩, True.intro⟩, step132194⟩, True.intro⟩, step132195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132196 : Forces 13 101 11 [1,3,0,8,0,0,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step208468 : Forces 13 101 12 [1,3,10,8,0,0,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step208469 : Forces 13 101 12 [1,3,10,8,11,0,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step300798 : Forces 13 101 13 [1,3,10,8,0,11,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step300799 : Forces 13 101 13 [1,3,10,8,12,11,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482641cc),(4445,p 0x39ce)] ?_
  decide +kernel

theorem step300800 : Forces 13 101 13 [1,3,10,8,0,11,12,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step300801 : Forces 13 101 13 [1,3,10,8,0,11,0,9,6,12,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step208470 : Forces 13 101 12 [1,3,10,8,0,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300799⟩, True.intro⟩, step300800⟩, True.intro⟩, True.intro⟩, step300801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208471 : Forces 13 101 12 [1,3,10,8,0,0,11,9,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x64a52479a2948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step208472 : Forces 13 101 12 [1,3,10,8,0,0,0,9,6,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step132197 : Forces 13 101 11 [1,3,10,8,0,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208469⟩, step208470⟩, step208471⟩, True.intro⟩, True.intro⟩, step208472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208473 : Forces 13 101 12 [1,3,0,8,10,0,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208474 : Forces 13 101 12 [1,3,11,8,10,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300802 : Forces 13 101 13 [1,3,0,8,10,11,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300803 : Forces 13 101 13 [1,3,12,8,10,11,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300804 : Forces 13 101 13 [1,3,0,8,10,11,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step300805 : Forces 13 101 13 [1,3,0,8,10,11,0,9,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step208475 : Forces 13 101 12 [1,3,0,8,10,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300804⟩, True.intro⟩, True.intro⟩, step300805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300806 : Forces 13 101 13 [1,3,0,8,10,0,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300807 : Forces 13 101 13 [1,3,12,8,10,0,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375733 : Forces 13 101 14 [1,3,0,8,10,12,11,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417208 : Forces 13 101 15 [1,3,13,8,10,12,11,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step417209 : Forces 13 101 15 [1,3,13,8,10,12,11,9,6,14,5,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step375734 : Forces 13 101 14 [1,3,13,8,10,12,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step417208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375735 : Forces 13 101 14 [1,3,0,8,10,12,11,9,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step300808 : Forces 13 101 13 [1,3,0,8,10,12,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300809 : Forces 13 101 13 [1,3,0,8,10,0,11,9,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step208476 : Forces 13 101 12 [1,3,0,8,10,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300807⟩, True.intro⟩, True.intro⟩, step300808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208477 : Forces 13 101 12 [1,3,0,8,10,0,0,9,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132198 : Forces 13 101 11 [1,3,0,8,10,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208474⟩, True.intro⟩, True.intro⟩, step208475⟩, step208476⟩, True.intro⟩, True.intro⟩, step208477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208478 : Forces 13 101 12 [1,3,0,8,0,10,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208479 : Forces 13 101 12 [1,3,11,8,0,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300810 : Forces 13 101 13 [1,3,0,8,11,10,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300811 : Forces 13 101 13 [1,3,12,8,11,10,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300812 : Forces 13 101 13 [1,3,0,8,11,10,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step300813 : Forces 13 101 13 [1,3,0,8,11,10,0,9,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208480 : Forces 13 101 12 [1,3,0,8,11,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300812⟩, True.intro⟩, True.intro⟩, step300813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300814 : Forces 13 101 13 [1,3,0,8,0,10,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300815 : Forces 13 101 13 [1,3,12,8,0,10,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300816 : Forces 13 101 13 [1,3,0,8,12,10,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step300817 : Forces 13 101 13 [1,3,0,8,0,10,11,9,6,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step208481 : Forces 13 101 12 [1,3,0,8,0,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300815⟩, True.intro⟩, step300816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208482 : Forces 13 101 12 [1,3,0,8,0,10,0,9,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132199 : Forces 13 101 11 [1,3,0,8,0,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208479⟩, True.intro⟩, step208480⟩, True.intro⟩, step208481⟩, True.intro⟩, True.intro⟩, step208482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208483 : Forces 13 101 12 [1,3,0,8,0,0,10,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208484 : Forces 13 101 12 [1,3,11,8,0,0,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step208485 : Forces 13 101 12 [1,3,0,8,11,0,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step300818 : Forces 13 101 13 [1,3,0,8,0,11,10,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300819 : Forces 13 101 13 [1,3,12,8,0,11,10,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375736 : Forces 13 101 14 [1,3,0,8,12,11,10,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375737 : Forces 13 101 14 [1,3,13,8,12,11,10,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375738 : Forces 13 101 14 [1,3,0,8,12,11,10,9,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300820 : Forces 13 101 13 [1,3,0,8,12,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300821 : Forces 13 101 13 [1,3,0,8,0,11,10,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208486 : Forces 13 101 12 [1,3,0,8,0,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300819⟩, True.intro⟩, step300820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208487 : Forces 13 101 12 [1,3,0,8,0,0,10,9,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step132200 : Forces 13 101 11 [1,3,0,8,0,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208484⟩, True.intro⟩, step208485⟩, step208486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132201 : Forces 13 101 11 [1,3,0,8,0,0,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72675 : Forces 13 101 10 [1,3,0,8,0,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step132196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132197⟩, True.intro⟩, step132198⟩, step132199⟩, step132200⟩, True.intro⟩, True.intro⟩, step132201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132202 : Forces 13 101 11 [1,3,0,8,0,0,0,0,6,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step132203 : Forces 13 101 11 [1,3,10,8,0,0,0,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step208488 : Forces 13 101 12 [1,3,0,8,10,0,0,0,6,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step208489 : Forces 13 101 12 [1,3,11,8,10,0,0,0,6,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300822 : Forces 13 101 13 [1,3,0,8,10,11,0,0,6,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step300823 : Forces 13 101 13 [1,3,12,8,10,11,0,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375739 : Forces 13 101 14 [1,3,0,8,10,11,12,0,6,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375740 : Forces 13 101 14 [1,3,13,8,10,11,12,0,6,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375741 : Forces 13 101 14 [1,3,0,8,10,11,12,13,6,9,5,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step300824 : Forces 13 101 13 [1,3,0,8,10,11,12,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step375739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300825 : Forces 13 101 13 [1,3,0,8,10,11,0,12,6,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step208490 : Forces 13 101 12 [1,3,0,8,10,11,0,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step300822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300824⟩, step300825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300826 : Forces 13 101 13 [1,3,0,8,10,0,11,0,6,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300827 : Forces 13 101 13 [1,3,12,8,10,0,11,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300828 : Forces 13 101 13 [1,3,0,8,10,12,11,0,6,9,5,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step300829 : Forces 13 101 13 [1,3,0,8,10,0,11,12,6,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step208491 : Forces 13 101 12 [1,3,0,8,10,0,11,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step300826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300827⟩, True.intro⟩, True.intro⟩, step300828⟩, True.intro⟩, step300829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208492 : Forces 13 101 12 [1,3,0,8,10,0,0,11,6,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step132204 : Forces 13 101 11 [1,3,0,8,10,0,0,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step208488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208489⟩, True.intro⟩, True.intro⟩, step208490⟩, step208491⟩, step208492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208493 : Forces 13 101 12 [1,3,0,8,0,10,0,0,6,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208494 : Forces 13 101 12 [1,3,11,8,0,10,0,0,6,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300830 : Forces 13 101 13 [1,3,0,8,11,10,0,0,6,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step300831 : Forces 13 101 13 [1,3,12,8,11,10,0,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300832 : Forces 13 101 13 [1,3,0,8,11,10,12,0,6,9,5,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step300833 : Forces 13 101 13 [1,3,0,8,11,10,0,12,6,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step208495 : Forces 13 101 12 [1,3,0,8,11,10,0,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step300830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300832⟩, step300833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300834 : Forces 13 101 13 [1,3,0,8,0,10,11,0,6,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300835 : Forces 13 101 13 [1,3,12,8,0,10,11,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300836 : Forces 13 101 13 [1,3,0,8,12,10,11,0,6,9,5,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step300837 : Forces 13 101 13 [1,3,0,8,0,10,11,12,6,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step208496 : Forces 13 101 12 [1,3,0,8,0,10,11,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step300834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300835⟩, True.intro⟩, step300836⟩, True.intro⟩, True.intro⟩, step300837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208497 : Forces 13 101 12 [1,3,0,8,0,10,0,11,6,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132205 : Forces 13 101 11 [1,3,0,8,0,10,0,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step208493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208494⟩, True.intro⟩, step208495⟩, True.intro⟩, step208496⟩, step208497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208498 : Forces 13 101 12 [1,3,0,8,0,0,10,0,6,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step208499 : Forces 13 101 12 [1,3,11,8,0,0,10,0,6,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300838 : Forces 13 101 13 [1,3,0,8,11,0,10,0,6,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300839 : Forces 13 101 13 [1,3,12,8,11,0,10,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300840 : Forces 13 101 13 [1,3,0,8,11,12,10,0,6,9,5,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step300841 : Forces 13 101 13 [1,3,0,8,11,0,10,12,6,9,5,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step208500 : Forces 13 101 12 [1,3,0,8,11,0,10,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step300838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300839⟩, True.intro⟩, True.intro⟩, step300840⟩, True.intro⟩, step300841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300842 : Forces 13 101 13 [1,3,0,8,0,11,10,0,6,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300843 : Forces 13 101 13 [1,3,12,8,0,11,10,0,6,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300844 : Forces 13 101 13 [1,3,0,8,12,11,10,0,6,9,5,2] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step300845 : Forces 13 101 13 [1,3,0,8,0,11,10,12,6,9,5,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step208501 : Forces 13 101 12 [1,3,0,8,0,11,10,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step300842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300843⟩, True.intro⟩, step300844⟩, True.intro⟩, True.intro⟩, step300845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208502 : Forces 13 101 12 [1,3,0,8,0,0,10,11,6,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step132206 : Forces 13 101 11 [1,3,0,8,0,0,10,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step208498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208499⟩, True.intro⟩, step208500⟩, step208501⟩, True.intro⟩, step208502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132207 : Forces 13 101 11 [1,3,0,8,0,0,0,10,6,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72676 : Forces 13 101 10 [1,3,0,8,0,0,0,0,6,9,5,2] [] Required := by
  refine splitGap ?_ step132202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132203⟩, True.intro⟩, step132204⟩, step132205⟩, step132206⟩, step132207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33674 : Forces 13 101 9 [1,3,0,8,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step72670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72671⟩, True.intro⟩, step72672⟩, step72673⟩, step72674⟩, step72675⟩, True.intro⟩, step72676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72677 : Forces 13 101 10 [1,3,0,0,8,0,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
