import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66815 : Forces 13 101 10 [1,7,0,6,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step122354 : Forces 13 101 11 [1,7,9,6,0,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step122355 : Forces 13 101 11 [1,7,9,6,10,0,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step122356 : Forces 13 101 11 [1,7,9,6,0,10,0,0,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1931492e992730f1ca40c51852882942),(2,p 0x64c5249a641cc3462902946),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step195558 : Forces 13 101 12 [1,7,9,6,0,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step195559 : Forces 13 101 12 [1,7,9,6,11,0,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step195560 : Forces 13 101 12 [1,7,9,6,0,11,10,0,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a497250712830f1ca40c51852882942),(2,p 0x193149264a0e3462902946)] ?_
  decide +kernel

theorem step195561 : Forces 13 101 12 [1,7,9,6,0,0,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step195562 : Forces 13 101 12 [1,7,9,6,0,0,10,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122357 : Forces 13 101 11 [1,7,9,6,0,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195559⟩, step195560⟩, True.intro⟩, step195561⟩, True.intro⟩, step195562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122358 : Forces 13 101 11 [1,7,9,6,0,0,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314918a4134cf1ca40c51852882942),(666,p 0x3262924d13462902946),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step122359 : Forces 13 101 11 [1,7,9,6,0,0,0,0,4,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66816 : Forces 13 101 10 [1,7,9,6,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122355⟩, step122356⟩, step122357⟩, step122358⟩, True.intro⟩, step122359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122360 : Forces 13 101 11 [1,7,0,6,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122361 : Forces 13 101 11 [1,7,10,6,9,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195563 : Forces 13 101 12 [1,7,0,6,9,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195564 : Forces 13 101 12 [1,7,11,6,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step284519 : Forces 13 101 13 [1,7,0,6,9,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284520 : Forces 13 101 13 [1,7,12,6,9,10,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step366407 : Forces 13 101 14 [1,7,0,6,9,10,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366408 : Forces 13 101 14 [1,7,13,6,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step366409 : Forces 13 101 14 [1,7,0,6,9,10,11,12,4,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step284521 : Forces 13 101 13 [1,7,0,6,9,10,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284522 : Forces 13 101 13 [1,7,0,6,9,10,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195565 : Forces 13 101 12 [1,7,0,6,9,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284521⟩, True.intro⟩, step284522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195566 : Forces 13 101 12 [1,7,0,6,9,10,0,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step195567 : Forces 13 101 12 [1,7,0,6,9,10,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122362 : Forces 13 101 11 [1,7,0,6,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195565⟩, step195566⟩, True.intro⟩, step195567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195568 : Forces 13 101 12 [1,7,0,6,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195569 : Forces 13 101 12 [1,7,11,6,9,0,10,0,4,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284523 : Forces 13 101 13 [1,7,0,6,9,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284524 : Forces 13 101 13 [1,7,12,6,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step284525 : Forces 13 101 13 [1,7,0,6,9,11,10,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284526 : Forces 13 101 13 [1,7,0,6,9,11,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195570 : Forces 13 101 12 [1,7,0,6,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284525⟩, True.intro⟩, step284526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195571 : Forces 13 101 12 [1,7,0,6,9,0,10,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step195572 : Forces 13 101 12 [1,7,0,6,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122363 : Forces 13 101 11 [1,7,0,6,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195569⟩, True.intro⟩, True.intro⟩, step195570⟩, True.intro⟩, step195571⟩, True.intro⟩, step195572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195573 : Forces 13 101 12 [1,7,0,6,9,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195574 : Forces 13 101 12 [1,7,11,6,9,0,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step284527 : Forces 13 101 13 [1,7,0,6,9,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284528 : Forces 13 101 13 [1,7,12,6,9,11,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step284529 : Forces 13 101 13 [1,7,0,6,9,11,12,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284530 : Forces 13 101 13 [1,7,0,6,9,11,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195575 : Forces 13 101 12 [1,7,0,6,9,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284529⟩, True.intro⟩, True.intro⟩, step284530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284531 : Forces 13 101 13 [1,7,0,6,9,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284532 : Forces 13 101 13 [1,7,12,6,9,0,11,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step284533 : Forces 13 101 13 [1,7,0,6,9,12,11,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284534 : Forces 13 101 13 [1,7,0,6,9,0,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195576 : Forces 13 101 12 [1,7,0,6,9,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284532⟩, True.intro⟩, True.intro⟩, step284533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195577 : Forces 13 101 12 [1,7,0,6,9,0,0,10,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122364 : Forces 13 101 11 [1,7,0,6,9,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195574⟩, True.intro⟩, True.intro⟩, step195575⟩, step195576⟩, True.intro⟩, True.intro⟩, step195577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122365 : Forces 13 101 11 [1,7,0,6,9,0,0,0,4,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66817 : Forces 13 101 10 [1,7,0,6,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122361⟩, True.intro⟩, True.intro⟩, step122362⟩, step122363⟩, step122364⟩, True.intro⟩, step122365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122366 : Forces 13 101 11 [1,7,0,6,0,9,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195578 : Forces 13 101 12 [1,7,10,6,0,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195579 : Forces 13 101 12 [1,7,10,6,11,9,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step284535 : Forces 13 101 13 [1,7,10,6,0,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284536 : Forces 13 101 13 [1,7,10,6,12,9,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step284537 : Forces 13 101 13 [1,7,10,6,0,9,11,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step284538 : Forces 13 101 13 [1,7,10,6,0,9,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195580 : Forces 13 101 12 [1,7,10,6,0,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284536⟩, True.intro⟩, True.intro⟩, step284537⟩, True.intro⟩, step284538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284539 : Forces 13 101 13 [1,7,10,6,0,9,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284540 : Forces 13 101 13 [1,7,10,6,12,9,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step284541 : Forces 13 101 13 [1,7,10,6,0,9,12,11,4,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step284542 : Forces 13 101 13 [1,7,10,6,0,9,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195581 : Forces 13 101 12 [1,7,10,6,0,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284540⟩, True.intro⟩, step284541⟩, True.intro⟩, True.intro⟩, step284542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195582 : Forces 13 101 12 [1,7,10,6,0,9,0,0,4,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122367 : Forces 13 101 11 [1,7,10,6,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195579⟩, True.intro⟩, step195580⟩, step195581⟩, True.intro⟩, step195582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195583 : Forces 13 101 12 [1,7,0,6,10,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195584 : Forces 13 101 12 [1,7,11,6,10,9,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step284543 : Forces 13 101 13 [1,7,0,6,10,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284544 : Forces 13 101 13 [1,7,12,6,10,9,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step284545 : Forces 13 101 13 [1,7,0,6,10,9,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284546 : Forces 13 101 13 [1,7,0,6,10,9,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195585 : Forces 13 101 12 [1,7,0,6,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284545⟩, True.intro⟩, step284546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284547 : Forces 13 101 13 [1,7,0,6,10,9,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284548 : Forces 13 101 13 [1,7,12,6,10,9,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step366410 : Forces 13 101 14 [1,7,0,6,10,9,12,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366411 : Forces 13 101 14 [1,7,13,6,10,9,12,11,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step366412 : Forces 13 101 14 [1,7,0,6,10,9,12,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284549 : Forces 13 101 13 [1,7,0,6,10,9,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284550 : Forces 13 101 13 [1,7,0,6,10,9,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195586 : Forces 13 101 12 [1,7,0,6,10,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284549⟩, True.intro⟩, True.intro⟩, step284550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195587 : Forces 13 101 12 [1,7,0,6,10,9,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122368 : Forces 13 101 11 [1,7,0,6,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195585⟩, step195586⟩, True.intro⟩, step195587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195588 : Forces 13 101 12 [1,7,0,6,0,9,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195589 : Forces 13 101 12 [1,7,11,6,0,9,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284551 : Forces 13 101 13 [1,7,0,6,11,9,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284552 : Forces 13 101 13 [1,7,12,6,11,9,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284553 : Forces 13 101 13 [1,7,0,6,11,9,10,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284554 : Forces 13 101 13 [1,7,0,6,11,9,10,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195590 : Forces 13 101 12 [1,7,0,6,11,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284553⟩, True.intro⟩, step284554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284555 : Forces 13 101 13 [1,7,0,6,0,9,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284556 : Forces 13 101 13 [1,7,12,6,0,9,10,11,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step284557 : Forces 13 101 13 [1,7,0,6,12,9,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284558 : Forces 13 101 13 [1,7,0,6,0,9,10,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step195591 : Forces 13 101 12 [1,7,0,6,0,9,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284556⟩, True.intro⟩, step284557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195592 : Forces 13 101 12 [1,7,0,6,0,9,10,0,4,11,2,3] [] Required := by
  refine priced 9999 [(278,p 0x324a0e25061e394824418820c2),(833,p 0x2a4a0e21061e314824418820c2),(833,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step122369 : Forces 13 101 11 [1,7,0,6,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195589⟩, True.intro⟩, step195590⟩, True.intro⟩, True.intro⟩, step195591⟩, True.intro⟩, step195592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195593 : Forces 13 101 12 [1,7,0,6,0,9,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step284559 : Forces 13 101 13 [1,7,11,6,0,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284560 : Forces 13 101 13 [1,7,11,6,12,9,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step366413 : Forces 13 101 14 [1,7,11,6,0,9,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step366414 : Forces 13 101 14 [1,7,11,6,13,9,12,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step366415 : Forces 13 101 14 [1,7,11,6,0,9,12,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step284561 : Forces 13 101 13 [1,7,11,6,0,9,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284562 : Forces 13 101 13 [1,7,11,6,0,9,0,10,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195594 : Forces 13 101 12 [1,7,11,6,0,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284560⟩, True.intro⟩, step284561⟩, True.intro⟩, True.intro⟩, step284562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284563 : Forces 13 101 13 [1,7,0,6,11,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284564 : Forces 13 101 13 [1,7,12,6,11,9,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step284565 : Forces 13 101 13 [1,7,0,6,11,9,12,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284566 : Forces 13 101 13 [1,7,0,6,11,9,0,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195595 : Forces 13 101 12 [1,7,0,6,11,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284565⟩, True.intro⟩, True.intro⟩, step284566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284567 : Forces 13 101 13 [1,7,0,6,0,9,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284568 : Forces 13 101 13 [1,7,12,6,0,9,11,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step284569 : Forces 13 101 13 [1,7,0,6,12,9,11,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284570 : Forces 13 101 13 [1,7,0,6,0,9,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195596 : Forces 13 101 12 [1,7,0,6,0,9,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284568⟩, True.intro⟩, step284569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195597 : Forces 13 101 12 [1,7,0,6,0,9,0,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122370 : Forces 13 101 11 [1,7,0,6,0,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195594⟩, True.intro⟩, step195595⟩, True.intro⟩, step195596⟩, True.intro⟩, True.intro⟩, step195597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122371 : Forces 13 101 11 [1,7,0,6,0,9,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step66818 : Forces 13 101 10 [1,7,0,6,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122367⟩, True.intro⟩, step122368⟩, True.intro⟩, step122369⟩, step122370⟩, True.intro⟩, step122371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122372 : Forces 13 101 11 [1,7,0,6,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step195598 : Forces 13 101 12 [1,7,10,6,0,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step195599 : Forces 13 101 12 [1,7,10,6,11,0,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step284571 : Forces 13 101 13 [1,7,10,6,0,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284572 : Forces 13 101 13 [1,7,10,6,12,11,9,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step284573 : Forces 13 101 13 [1,7,10,6,0,11,9,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step284574 : Forces 13 101 13 [1,7,10,6,0,11,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195600 : Forces 13 101 12 [1,7,10,6,0,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284572⟩, True.intro⟩, True.intro⟩, step284573⟩, True.intro⟩, step284574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195601 : Forces 13 101 12 [1,7,10,6,0,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step195602 : Forces 13 101 12 [1,7,10,6,0,0,9,0,4,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122373 : Forces 13 101 11 [1,7,10,6,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195599⟩, step195600⟩, True.intro⟩, step195601⟩, True.intro⟩, step195602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195603 : Forces 13 101 12 [1,7,0,6,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284575 : Forces 13 101 13 [1,7,11,6,10,0,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284576 : Forces 13 101 13 [1,7,11,6,10,12,9,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step284577 : Forces 13 101 13 [1,7,11,6,10,0,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284578 : Forces 13 101 13 [1,7,11,6,10,0,9,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195604 : Forces 13 101 12 [1,7,11,6,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284576⟩, True.intro⟩, step284577⟩, True.intro⟩, step284578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284579 : Forces 13 101 13 [1,7,0,6,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284580 : Forces 13 101 13 [1,7,12,6,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step284581 : Forces 13 101 13 [1,7,0,6,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284582 : Forces 13 101 13 [1,7,0,6,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195605 : Forces 13 101 12 [1,7,0,6,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284581⟩, True.intro⟩, step284582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284583 : Forces 13 101 13 [1,7,0,6,10,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284584 : Forces 13 101 13 [1,7,12,6,10,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step366416 : Forces 13 101 14 [1,7,0,6,10,12,9,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366417 : Forces 13 101 14 [1,7,13,6,10,12,9,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step366418 : Forces 13 101 14 [1,7,0,6,10,12,9,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284585 : Forces 13 101 13 [1,7,0,6,10,12,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284586 : Forces 13 101 13 [1,7,0,6,10,0,9,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195606 : Forces 13 101 12 [1,7,0,6,10,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284584⟩, True.intro⟩, True.intro⟩, step284585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195607 : Forces 13 101 12 [1,7,0,6,10,0,9,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122374 : Forces 13 101 11 [1,7,0,6,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195604⟩, True.intro⟩, True.intro⟩, step195605⟩, True.intro⟩, step195606⟩, True.intro⟩, step195607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195608 : Forces 13 101 12 [1,7,0,6,0,10,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195609 : Forces 13 101 12 [1,7,11,6,0,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284587 : Forces 13 101 13 [1,7,0,6,11,10,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284588 : Forces 13 101 13 [1,7,12,6,11,10,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284589 : Forces 13 101 13 [1,7,0,6,11,10,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284590 : Forces 13 101 13 [1,7,0,6,11,10,9,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195610 : Forces 13 101 12 [1,7,0,6,11,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284589⟩, True.intro⟩, step284590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284591 : Forces 13 101 13 [1,7,0,6,0,10,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284592 : Forces 13 101 13 [1,7,12,6,0,10,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step366419 : Forces 13 101 14 [1,7,0,6,12,10,9,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366420 : Forces 13 101 14 [1,7,13,6,12,10,9,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step366421 : Forces 13 101 14 [1,7,0,6,12,10,9,11,4,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step284593 : Forces 13 101 13 [1,7,0,6,12,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284594 : Forces 13 101 13 [1,7,0,6,0,10,9,11,4,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step195611 : Forces 13 101 12 [1,7,0,6,0,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284592⟩, True.intro⟩, step284593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195612 : Forces 13 101 12 [1,7,0,6,0,10,9,0,4,11,2,3] [] Required := by
  refine priced 9999 [(278,p 0x324a0e25061e394824418820c2),(833,p 0x2a4a0e21061e314824418820c2),(833,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step122375 : Forces 13 101 11 [1,7,0,6,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195609⟩, True.intro⟩, step195610⟩, True.intro⟩, True.intro⟩, step195611⟩, True.intro⟩, step195612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195613 : Forces 13 101 12 [1,7,0,6,0,0,9,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195614 : Forces 13 101 12 [1,7,11,6,0,0,9,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step284595 : Forces 13 101 13 [1,7,0,6,11,0,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284596 : Forces 13 101 13 [1,7,12,6,11,0,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284597 : Forces 13 101 13 [1,7,0,6,11,12,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step284598 : Forces 13 101 13 [1,7,0,6,11,0,9,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195615 : Forces 13 101 12 [1,7,0,6,11,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284596⟩, True.intro⟩, True.intro⟩, step284597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284599 : Forces 13 101 13 [1,7,0,6,0,11,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284600 : Forces 13 101 13 [1,7,12,6,0,11,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284601 : Forces 13 101 13 [1,7,0,6,12,11,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step284602 : Forces 13 101 13 [1,7,0,6,0,11,9,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195616 : Forces 13 101 12 [1,7,0,6,0,11,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284600⟩, True.intro⟩, step284601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195617 : Forces 13 101 12 [1,7,0,6,0,0,9,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step122376 : Forces 13 101 11 [1,7,0,6,0,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195614⟩, True.intro⟩, step195615⟩, step195616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122377 : Forces 13 101 11 [1,7,0,6,0,0,9,0,4,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66819 : Forces 13 101 10 [1,7,0,6,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122373⟩, True.intro⟩, step122374⟩, step122375⟩, True.intro⟩, step122376⟩, True.intro⟩, step122377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122378 : Forces 13 101 11 [1,7,0,6,0,0,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step122379 : Forces 13 101 11 [1,7,10,6,0,0,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step195618 : Forces 13 101 12 [1,7,0,6,10,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195619 : Forces 13 101 12 [1,7,11,6,10,0,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x32629231482699062873103186),(278,p 0x19314918a4134473143188)] ?_
  decide +kernel

theorem step284603 : Forces 13 101 13 [1,7,0,6,10,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284604 : Forces 13 101 13 [1,7,12,6,10,11,0,9,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step284605 : Forces 13 101 13 [1,7,0,6,10,11,12,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284606 : Forces 13 101 13 [1,7,0,6,10,11,0,9,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195620 : Forces 13 101 12 [1,7,0,6,10,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284605⟩, True.intro⟩, True.intro⟩, step284606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284607 : Forces 13 101 13 [1,7,0,6,10,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284608 : Forces 13 101 13 [1,7,12,6,10,0,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step412858 : Forces 13 101 15 [1,7,0,6,10,12,11,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412859 : Forces 13 101 15 [1,7,14,6,10,12,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step412860 : Forces 13 101 15 [1,7,0,6,10,12,11,9,4,14,2,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step366422 : Forces 13 101 14 [1,7,0,6,10,12,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284609 : Forces 13 101 13 [1,7,0,6,10,12,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366422
  decide +kernel

theorem step284610 : Forces 13 101 13 [1,7,0,6,10,0,11,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195621 : Forces 13 101 12 [1,7,0,6,10,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284608⟩, True.intro⟩, True.intro⟩, step284609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195622 : Forces 13 101 12 [1,7,0,6,10,0,0,9,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122380 : Forces 13 101 11 [1,7,0,6,10,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195619⟩, True.intro⟩, True.intro⟩, step195620⟩, step195621⟩, True.intro⟩, True.intro⟩, step195622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195623 : Forces 13 101 12 [1,7,0,6,0,10,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step284611 : Forces 13 101 13 [1,7,11,6,0,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284612 : Forces 13 101 13 [1,7,11,6,12,10,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284613 : Forces 13 101 13 [1,7,11,6,0,10,12,9,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step284614 : Forces 13 101 13 [1,7,11,6,0,10,0,9,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195624 : Forces 13 101 12 [1,7,11,6,0,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284612⟩, True.intro⟩, step284613⟩, True.intro⟩, True.intro⟩, step284614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284615 : Forces 13 101 13 [1,7,0,6,11,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284616 : Forces 13 101 13 [1,7,12,6,11,10,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step284617 : Forces 13 101 13 [1,7,0,6,11,10,12,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284618 : Forces 13 101 13 [1,7,0,6,11,10,0,9,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195625 : Forces 13 101 12 [1,7,0,6,11,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284617⟩, True.intro⟩, True.intro⟩, step284618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284619 : Forces 13 101 13 [1,7,0,6,0,10,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284620 : Forces 13 101 13 [1,7,12,6,0,10,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step412861 : Forces 13 101 15 [1,7,0,6,12,10,11,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412862 : Forces 13 101 15 [1,7,14,6,12,10,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step412863 : Forces 13 101 15 [1,7,0,6,12,10,11,9,4,14,2,3] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step366423 : Forces 13 101 14 [1,7,0,6,12,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284621 : Forces 13 101 13 [1,7,0,6,12,10,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366423
  decide +kernel

theorem step284622 : Forces 13 101 13 [1,7,0,6,0,10,11,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195626 : Forces 13 101 12 [1,7,0,6,0,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284620⟩, True.intro⟩, step284621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195627 : Forces 13 101 12 [1,7,0,6,0,10,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122381 : Forces 13 101 11 [1,7,0,6,0,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195624⟩, True.intro⟩, step195625⟩, True.intro⟩, step195626⟩, True.intro⟩, True.intro⟩, step195627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195628 : Forces 13 101 12 [1,7,0,6,0,0,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195629 : Forces 13 101 12 [1,7,11,6,0,0,10,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step284623 : Forces 13 101 13 [1,7,0,6,11,0,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284624 : Forces 13 101 13 [1,7,12,6,11,0,10,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284625 : Forces 13 101 13 [1,7,0,6,11,12,10,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step284626 : Forces 13 101 13 [1,7,0,6,11,0,10,9,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195630 : Forces 13 101 12 [1,7,0,6,11,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284624⟩, True.intro⟩, True.intro⟩, step284625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284627 : Forces 13 101 13 [1,7,0,6,0,11,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284628 : Forces 13 101 13 [1,7,12,6,0,11,10,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284629 : Forces 13 101 13 [1,7,0,6,12,11,10,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step284630 : Forces 13 101 13 [1,7,0,6,0,11,10,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195631 : Forces 13 101 12 [1,7,0,6,0,11,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284628⟩, True.intro⟩, step284629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195632 : Forces 13 101 12 [1,7,0,6,0,0,10,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122382 : Forces 13 101 11 [1,7,0,6,0,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195629⟩, True.intro⟩, step195630⟩, step195631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122383 : Forces 13 101 11 [1,7,0,6,0,0,0,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step66820 : Forces 13 101 10 [1,7,0,6,0,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122379⟩, True.intro⟩, step122380⟩, step122381⟩, step122382⟩, True.intro⟩, True.intro⟩, step122383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66821 : Forces 13 101 10 [1,7,0,6,0,0,0,0,4,9,2,3] [] Required := by
  refine priced 9999 [(769,p 0xca689e31482c418820c2),(769,p 0x9a679e314824418820c2),(770,p 0x89e6962948)] ?_
  decide +kernel

theorem step31552 : Forces 13 101 9 [1,7,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66816⟩, True.intro⟩, step66817⟩, step66818⟩, step66819⟩, step66820⟩, True.intro⟩, step66821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14268 : Forces 13 101 8 [1,7,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31552
  decide +kernel

theorem step14269 : Forces 13 101 8 [1,0,7,6,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(231,p 0x64c524ca699e394818a3162882),(77,p 0x64c524ca699e314818a3162882),(230,p 0x64c524ba699e314818a3162882),(308,p 0x64c524aa699e314814a3122082),(231,p 0x64c5249a699e314814a3122082),(308,p 0x64c5249a689a314814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

end Pure13L101
