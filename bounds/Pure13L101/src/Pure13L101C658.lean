import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64862 : Forces 13 101 10 [1,7,0,4,0,0,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step64863 : Forces 13 101 10 [1,7,9,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x3262925d34cf1ca40c51852882942),(2,p 0xc98a4934d13462902946),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step119382 : Forces 13 101 11 [1,7,0,4,9,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step119383 : Forces 13 101 11 [1,7,10,4,9,0,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step189892 : Forces 13 101 12 [1,7,0,4,9,10,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189893 : Forces 13 101 12 [1,7,11,4,9,10,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step277597 : Forces 13 101 13 [1,7,0,4,9,10,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277598 : Forces 13 101 13 [1,7,12,4,9,10,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277599 : Forces 13 101 13 [1,7,0,4,9,10,11,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step277600 : Forces 13 101 13 [1,7,0,4,9,10,11,0,6,12,2,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step189894 : Forces 13 101 12 [1,7,0,4,9,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277599⟩, True.intro⟩, step277600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277601 : Forces 13 101 13 [1,7,0,4,9,10,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277602 : Forces 13 101 13 [1,7,12,4,9,10,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277603 : Forces 13 101 13 [1,7,0,4,9,10,12,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step277604 : Forces 13 101 13 [1,7,0,4,9,10,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189895 : Forces 13 101 12 [1,7,0,4,9,10,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277603⟩, True.intro⟩, True.intro⟩, step277604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189896 : Forces 13 101 12 [1,7,0,4,9,10,0,0,6,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119384 : Forces 13 101 11 [1,7,0,4,9,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189894⟩, step189895⟩, True.intro⟩, step189896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189897 : Forces 13 101 12 [1,7,0,4,9,0,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189898 : Forces 13 101 12 [1,7,11,4,9,0,10,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277605 : Forces 13 101 13 [1,7,0,4,9,11,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277606 : Forces 13 101 13 [1,7,12,4,9,11,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step410692 : Forces 13 101 15 [1,7,0,4,9,11,10,12,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410693 : Forces 13 101 15 [1,7,14,4,9,11,10,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step410694 : Forces 13 101 15 [1,7,0,4,9,11,10,12,6,14,2,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step362208 : Forces 13 101 14 [1,7,0,4,9,11,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step410692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277607 : Forces 13 101 13 [1,7,0,4,9,11,10,12,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362208
  decide +kernel

theorem step277608 : Forces 13 101 13 [1,7,0,4,9,11,10,0,6,12,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step189899 : Forces 13 101 12 [1,7,0,4,9,11,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277607⟩, True.intro⟩, step277608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277609 : Forces 13 101 13 [1,7,0,4,9,0,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277610 : Forces 13 101 13 [1,7,12,4,9,0,10,11,6,0,2,3] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step277611 : Forces 13 101 13 [1,7,0,4,9,12,10,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step277612 : Forces 13 101 13 [1,7,0,4,9,0,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189900 : Forces 13 101 12 [1,7,0,4,9,0,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277610⟩, True.intro⟩, True.intro⟩, step277611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189901 : Forces 13 101 12 [1,7,0,4,9,0,10,0,6,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119385 : Forces 13 101 11 [1,7,0,4,9,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189898⟩, True.intro⟩, True.intro⟩, step189899⟩, True.intro⟩, step189900⟩, True.intro⟩, step189901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189902 : Forces 13 101 12 [1,7,0,4,9,0,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189903 : Forces 13 101 12 [1,7,11,4,9,0,0,10,6,0,2,3] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step277613 : Forces 13 101 13 [1,7,0,4,9,11,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277614 : Forces 13 101 13 [1,7,12,4,9,11,0,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step410695 : Forces 13 101 15 [1,7,0,4,9,11,12,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410696 : Forces 13 101 15 [1,7,14,4,9,11,12,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step410697 : Forces 13 101 15 [1,7,0,4,9,11,12,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step362209 : Forces 13 101 14 [1,7,0,4,9,11,12,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step410695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277615 : Forces 13 101 13 [1,7,0,4,9,11,12,10,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362209
  decide +kernel

theorem step277616 : Forces 13 101 13 [1,7,0,4,9,11,0,10,6,12,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step189904 : Forces 13 101 12 [1,7,0,4,9,11,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277615⟩, True.intro⟩, True.intro⟩, step277616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277617 : Forces 13 101 13 [1,7,0,4,9,0,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277618 : Forces 13 101 13 [1,7,12,4,9,0,11,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277619 : Forces 13 101 13 [1,7,0,4,9,12,11,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step277620 : Forces 13 101 13 [1,7,0,4,9,0,11,10,6,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step189905 : Forces 13 101 12 [1,7,0,4,9,0,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277618⟩, True.intro⟩, True.intro⟩, step277619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189906 : Forces 13 101 12 [1,7,0,4,9,0,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119386 : Forces 13 101 11 [1,7,0,4,9,0,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step189902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189903⟩, True.intro⟩, True.intro⟩, step189904⟩, step189905⟩, True.intro⟩, True.intro⟩, step189906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119387 : Forces 13 101 11 [1,7,0,4,9,0,0,0,6,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x65344731439882c518828c2),(666,p 0x4d13c6314318824418820c2),(2667,p 0x89e318c)] ?_
  decide +kernel

theorem step64864 : Forces 13 101 10 [1,7,0,4,9,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step119382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119383⟩, True.intro⟩, True.intro⟩, step119384⟩, step119385⟩, step119386⟩, True.intro⟩, step119387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119388 : Forces 13 101 11 [1,7,0,4,0,9,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119389 : Forces 13 101 11 [1,7,10,4,0,9,0,0,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1931492e992730f1ca40c51852882942),(2,p 0x64c5249a641cc3462902946),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step189907 : Forces 13 101 12 [1,7,0,4,10,9,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189908 : Forces 13 101 12 [1,7,11,4,10,9,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step277621 : Forces 13 101 13 [1,7,0,4,10,9,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277622 : Forces 13 101 13 [1,7,12,4,10,9,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step277623 : Forces 13 101 13 [1,7,0,4,10,9,11,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step277624 : Forces 13 101 13 [1,7,0,4,10,9,11,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189909 : Forces 13 101 12 [1,7,0,4,10,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277623⟩, True.intro⟩, step277624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277625 : Forces 13 101 13 [1,7,0,4,10,9,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277626 : Forces 13 101 13 [1,7,12,4,10,9,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277627 : Forces 13 101 13 [1,7,0,4,10,9,12,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step277628 : Forces 13 101 13 [1,7,0,4,10,9,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189910 : Forces 13 101 12 [1,7,0,4,10,9,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277627⟩, True.intro⟩, True.intro⟩, step277628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189911 : Forces 13 101 12 [1,7,0,4,10,9,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step119390 : Forces 13 101 11 [1,7,0,4,10,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189909⟩, step189910⟩, True.intro⟩, step189911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189912 : Forces 13 101 12 [1,7,0,4,0,9,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189913 : Forces 13 101 12 [1,7,11,4,0,9,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step277629 : Forces 13 101 13 [1,7,0,4,11,9,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277630 : Forces 13 101 13 [1,7,12,4,11,9,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step362210 : Forces 13 101 14 [1,7,0,4,11,9,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362211 : Forces 13 101 14 [1,7,13,4,11,9,10,12,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step362212 : Forces 13 101 14 [1,7,0,4,11,9,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step277631 : Forces 13 101 13 [1,7,0,4,11,9,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step362210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277632 : Forces 13 101 13 [1,7,0,4,11,9,10,0,6,12,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step189914 : Forces 13 101 12 [1,7,0,4,11,9,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277631⟩, True.intro⟩, step277632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277633 : Forces 13 101 13 [1,7,0,4,0,9,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277634 : Forces 13 101 13 [1,7,12,4,0,9,10,11,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step277635 : Forces 13 101 13 [1,7,0,4,12,9,10,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step277636 : Forces 13 101 13 [1,7,0,4,0,9,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189915 : Forces 13 101 12 [1,7,0,4,0,9,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277634⟩, True.intro⟩, step277635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189916 : Forces 13 101 12 [1,7,0,4,0,9,10,0,6,11,2,3] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step119391 : Forces 13 101 11 [1,7,0,4,0,9,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189913⟩, True.intro⟩, step189914⟩, True.intro⟩, True.intro⟩, step189915⟩, True.intro⟩, step189916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189917 : Forces 13 101 12 [1,7,0,4,0,9,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277637 : Forces 13 101 13 [1,7,11,4,0,9,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277638 : Forces 13 101 13 [1,7,11,4,12,9,0,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277639 : Forces 13 101 13 [1,7,11,4,0,9,12,10,6,0,2,3] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step277640 : Forces 13 101 13 [1,7,11,4,0,9,0,10,6,12,2,3] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step189918 : Forces 13 101 12 [1,7,11,4,0,9,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277638⟩, True.intro⟩, step277639⟩, True.intro⟩, True.intro⟩, step277640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277641 : Forces 13 101 13 [1,7,0,4,11,9,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277642 : Forces 13 101 13 [1,7,12,4,11,9,0,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step362213 : Forces 13 101 14 [1,7,0,4,11,9,12,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362214 : Forces 13 101 14 [1,7,13,4,11,9,12,10,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step362215 : Forces 13 101 14 [1,7,0,4,11,9,12,10,6,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277643 : Forces 13 101 13 [1,7,0,4,11,9,12,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step362213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277644 : Forces 13 101 13 [1,7,0,4,11,9,0,10,6,12,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step189919 : Forces 13 101 12 [1,7,0,4,11,9,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277643⟩, True.intro⟩, True.intro⟩, step277644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277645 : Forces 13 101 13 [1,7,0,4,0,9,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277646 : Forces 13 101 13 [1,7,12,4,0,9,11,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277647 : Forces 13 101 13 [1,7,0,4,12,9,11,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277648 : Forces 13 101 13 [1,7,0,4,0,9,11,10,6,12,2,3] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step189920 : Forces 13 101 12 [1,7,0,4,0,9,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277646⟩, True.intro⟩, step277647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189921 : Forces 13 101 12 [1,7,0,4,0,9,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119392 : Forces 13 101 11 [1,7,0,4,0,9,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step189917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189918⟩, True.intro⟩, step189919⟩, True.intro⟩, step189920⟩, True.intro⟩, True.intro⟩, step189921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119393 : Forces 13 101 11 [1,7,0,4,0,9,0,0,6,10,2,3] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step64865 : Forces 13 101 10 [1,7,0,4,0,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step119388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119389⟩, True.intro⟩, step119390⟩, True.intro⟩, step119391⟩, step119392⟩, True.intro⟩, step119393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119394 : Forces 13 101 11 [1,7,0,4,0,0,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step119395 : Forces 13 101 11 [1,7,10,4,0,0,9,0,6,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e44f18a40a51852882942),(1111,p 0x64c52499283913462902946),(1111,p 0x8420318c)] ?_
  decide +kernel

theorem step189922 : Forces 13 101 12 [1,7,0,4,10,0,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189923 : Forces 13 101 12 [1,7,11,4,10,0,9,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277649 : Forces 13 101 13 [1,7,0,4,10,11,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277650 : Forces 13 101 13 [1,7,12,4,10,11,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step277651 : Forces 13 101 13 [1,7,0,4,10,11,9,12,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step277652 : Forces 13 101 13 [1,7,0,4,10,11,9,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189924 : Forces 13 101 12 [1,7,0,4,10,11,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277651⟩, True.intro⟩, step277652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277653 : Forces 13 101 13 [1,7,0,4,10,0,9,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277654 : Forces 13 101 13 [1,7,12,4,10,0,9,11,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step277655 : Forces 13 101 13 [1,7,0,4,10,12,9,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277656 : Forces 13 101 13 [1,7,0,4,10,0,9,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189925 : Forces 13 101 12 [1,7,0,4,10,0,9,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277654⟩, True.intro⟩, True.intro⟩, step277655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189926 : Forces 13 101 12 [1,7,0,4,10,0,9,0,6,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x324a0e44731439882c418820c2),(1,p 0x26420e3c6314318824318818c2)] ?_
  decide +kernel

theorem step119396 : Forces 13 101 11 [1,7,0,4,10,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189923⟩, True.intro⟩, True.intro⟩, step189924⟩, True.intro⟩, step189925⟩, True.intro⟩, step189926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189927 : Forces 13 101 12 [1,7,0,4,0,10,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189928 : Forces 13 101 12 [1,7,11,4,0,10,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step277657 : Forces 13 101 13 [1,7,0,4,11,10,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277658 : Forces 13 101 13 [1,7,12,4,11,10,9,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step277659 : Forces 13 101 13 [1,7,0,4,11,10,9,12,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step362216 : Forces 13 101 14 [1,7,0,4,11,10,9,0,6,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step362217 : Forces 13 101 14 [1,7,13,4,11,10,9,0,6,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step362218 : Forces 13 101 14 [1,7,0,4,11,10,9,13,6,12,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step277660 : Forces 13 101 13 [1,7,0,4,11,10,9,0,6,12,2,3] [] Required := by
  refine splitGap ?_ step362216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189929 : Forces 13 101 12 [1,7,0,4,11,10,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277659⟩, True.intro⟩, step277660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277661 : Forces 13 101 13 [1,7,0,4,0,10,9,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277662 : Forces 13 101 13 [1,7,12,4,0,10,9,11,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step277663 : Forces 13 101 13 [1,7,0,4,12,10,9,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277664 : Forces 13 101 13 [1,7,0,4,0,10,9,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189930 : Forces 13 101 12 [1,7,0,4,0,10,9,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277662⟩, True.intro⟩, step277663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189931 : Forces 13 101 12 [1,7,0,4,0,10,9,0,6,11,2,3] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step119397 : Forces 13 101 11 [1,7,0,4,0,10,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189928⟩, True.intro⟩, step189929⟩, True.intro⟩, True.intro⟩, step189930⟩, True.intro⟩, step189931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189932 : Forces 13 101 12 [1,7,0,4,0,0,9,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189933 : Forces 13 101 12 [1,7,11,4,0,0,9,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step277665 : Forces 13 101 13 [1,7,0,4,11,0,9,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277666 : Forces 13 101 13 [1,7,12,4,11,0,9,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step362219 : Forces 13 101 14 [1,7,0,4,11,12,9,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362220 : Forces 13 101 14 [1,7,13,4,11,12,9,10,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step362221 : Forces 13 101 14 [1,7,0,4,11,12,9,10,6,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277667 : Forces 13 101 13 [1,7,0,4,11,12,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step362219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277668 : Forces 13 101 13 [1,7,0,4,11,0,9,10,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step189934 : Forces 13 101 12 [1,7,0,4,11,0,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277666⟩, True.intro⟩, True.intro⟩, step277667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277669 : Forces 13 101 13 [1,7,0,4,0,11,9,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277670 : Forces 13 101 13 [1,7,12,4,0,11,9,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277671 : Forces 13 101 13 [1,7,0,4,12,11,9,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277672 : Forces 13 101 13 [1,7,0,4,0,11,9,10,6,12,2,3] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step189935 : Forces 13 101 12 [1,7,0,4,0,11,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277670⟩, True.intro⟩, step277671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189936 : Forces 13 101 12 [1,7,0,4,0,0,9,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119398 : Forces 13 101 11 [1,7,0,4,0,0,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step189932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189933⟩, True.intro⟩, step189934⟩, step189935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119399 : Forces 13 101 11 [1,7,0,4,0,0,9,0,6,10,2,3] [] Required := by
  refine priced 10003 [(1143,p 0x64941c89e39482c418820c2),(286,p 0x4c841c79a31482c418820c2),(571,p 0x1a294a)] ?_
  decide +kernel

theorem step64866 : Forces 13 101 10 [1,7,0,4,0,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step119394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119395⟩, True.intro⟩, step119396⟩, step119397⟩, True.intro⟩, step119398⟩, True.intro⟩, step119399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119400 : Forces 13 101 11 [1,7,0,4,0,0,0,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step119401 : Forces 13 101 11 [1,7,10,4,0,0,0,9,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314918a4134cf1ca40c51852882942),(666,p 0x3262924d13462902946),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step189937 : Forces 13 101 12 [1,7,0,4,10,0,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189938 : Forces 13 101 12 [1,7,11,4,10,0,0,9,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step277673 : Forces 13 101 13 [1,7,0,4,10,11,0,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277674 : Forces 13 101 13 [1,7,12,4,10,11,0,9,6,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step277675 : Forces 13 101 13 [1,7,0,4,10,11,12,9,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step277676 : Forces 13 101 13 [1,7,0,4,10,11,0,9,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189939 : Forces 13 101 12 [1,7,0,4,10,11,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step277673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277675⟩, True.intro⟩, True.intro⟩, step277676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277677 : Forces 13 101 13 [1,7,0,4,10,0,11,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277678 : Forces 13 101 13 [1,7,12,4,10,0,11,9,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step277679 : Forces 13 101 13 [1,7,0,4,10,12,11,9,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277680 : Forces 13 101 13 [1,7,0,4,10,0,11,9,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189940 : Forces 13 101 12 [1,7,0,4,10,0,11,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step277677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277678⟩, True.intro⟩, True.intro⟩, step277679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189941 : Forces 13 101 12 [1,7,0,4,10,0,0,9,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step119402 : Forces 13 101 11 [1,7,0,4,10,0,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step189937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189938⟩, True.intro⟩, True.intro⟩, step189939⟩, step189940⟩, True.intro⟩, True.intro⟩, step189941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189942 : Forces 13 101 12 [1,7,0,4,0,10,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189943 : Forces 13 101 12 [1,7,11,4,0,10,0,9,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189944 : Forces 13 101 12 [1,7,0,4,11,10,0,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277681 : Forces 13 101 13 [1,7,0,4,0,10,11,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277682 : Forces 13 101 13 [1,7,12,4,0,10,11,9,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step277683 : Forces 13 101 13 [1,7,0,4,12,10,11,9,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277684 : Forces 13 101 13 [1,7,0,4,0,10,11,9,6,12,2,3] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step189945 : Forces 13 101 12 [1,7,0,4,0,10,11,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step277681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277682⟩, True.intro⟩, step277683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189946 : Forces 13 101 12 [1,7,0,4,0,10,0,9,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119403 : Forces 13 101 11 [1,7,0,4,0,10,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step189942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189943⟩, True.intro⟩, step189944⟩, True.intro⟩, step189945⟩, True.intro⟩, True.intro⟩, step189946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189947 : Forces 13 101 12 [1,7,0,4,0,0,10,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189948 : Forces 13 101 12 [1,7,11,4,0,0,10,9,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189949 : Forces 13 101 12 [1,7,0,4,11,0,10,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277685 : Forces 13 101 13 [1,7,0,4,0,11,10,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277686 : Forces 13 101 13 [1,7,12,4,0,11,10,9,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362222 : Forces 13 101 14 [1,7,0,4,12,11,10,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362223 : Forces 13 101 14 [1,7,13,4,12,11,10,9,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step362224 : Forces 13 101 14 [1,7,0,4,12,11,10,9,6,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step277687 : Forces 13 101 13 [1,7,0,4,12,11,10,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step362222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277688 : Forces 13 101 13 [1,7,0,4,0,11,10,9,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step189950 : Forces 13 101 12 [1,7,0,4,0,11,10,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step277685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277686⟩, True.intro⟩, step277687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189951 : Forces 13 101 12 [1,7,0,4,0,0,10,9,6,11,2,3] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step119404 : Forces 13 101 11 [1,7,0,4,0,0,10,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step189947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189948⟩, True.intro⟩, step189949⟩, step189950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119405 : Forces 13 101 11 [1,7,0,4,0,0,0,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64867 : Forces 13 101 10 [1,7,0,4,0,0,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step119400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119401⟩, True.intro⟩, step119402⟩, step119403⟩, step119404⟩, True.intro⟩, True.intro⟩, step119405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64868 : Forces 13 101 10 [1,7,0,4,0,0,0,0,6,9,2,3] [] Required := by
  refine priced 9999 [(769,p 0xca689e31482c418820c2),(769,p 0x9a679e314824418820c2),(770,p 0x89e6962948)] ?_
  decide +kernel

theorem step30631 : Forces 13 101 9 [1,7,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64863⟩, True.intro⟩, step64864⟩, step64865⟩, step64866⟩, step64867⟩, True.intro⟩, step64868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14031 : Forces 13 101 8 [1,7,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30631
  decide +kernel

theorem step14032 : Forces 13 101 8 [1,0,7,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(231,p 0x64c524ca699e394818a3162882),(77,p 0x64c524ca699e314818a3162882),(230,p 0x64c524ba699e314818a3162882),(308,p 0x64c524aa699e314814a3122082),(231,p 0x64c5249a699e314814a3122082),(308,p 0x64c5249a689a314814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

theorem step30632 : Forces 13 101 9 [1,0,0,4,7,0,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step119406 : Forces 13 101 11 [1,8,0,4,7,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step119407 : Forces 13 101 11 [1,8,10,4,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step277689 : Forces 13 101 13 [1,8,0,4,7,10,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step277690 : Forces 13 101 13 [1,8,12,4,7,10,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step362225 : Forces 13 101 14 [1,8,0,4,7,10,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362226 : Forces 13 101 14 [1,8,13,4,7,10,12,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step362227 : Forces 13 101 14 [1,8,0,4,7,10,12,13,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step362228 : Forces 13 101 14 [1,8,0,4,7,10,12,0,6,13,2,3] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step277691 : Forces 13 101 13 [1,8,0,4,7,10,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step362225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362227⟩, True.intro⟩, step362228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277692 : Forces 13 101 13 [1,8,0,4,7,10,0,12,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c834518828c2)] ?_
  decide +kernel

theorem step277693 : Forces 13 101 13 [1,8,0,4,7,10,0,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189952 : Forces 13 101 12 [1,8,0,4,7,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277691⟩, step277692⟩, True.intro⟩, step277693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119408 : Forces 13 101 11 [1,8,0,4,7,10,0,0,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189952
  decide +kernel

theorem step277694 : Forces 13 101 13 [1,8,0,4,7,0,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step277695 : Forces 13 101 13 [1,8,12,4,7,0,10,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362229 : Forces 13 101 14 [1,8,0,4,7,12,10,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362230 : Forces 13 101 14 [1,8,13,4,7,12,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step362231 : Forces 13 101 14 [1,8,0,4,7,12,10,13,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step362232 : Forces 13 101 14 [1,8,0,4,7,12,10,0,6,13,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step277696 : Forces 13 101 13 [1,8,0,4,7,12,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step362229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362231⟩, True.intro⟩, step362232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277697 : Forces 13 101 13 [1,8,0,4,7,0,10,12,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step277698 : Forces 13 101 13 [1,8,0,4,7,0,10,0,6,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x324a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step189953 : Forces 13 101 12 [1,8,0,4,7,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277695⟩, True.intro⟩, True.intro⟩, step277696⟩, True.intro⟩, step277697⟩, True.intro⟩, step277698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119409 : Forces 13 101 11 [1,8,0,4,7,0,10,0,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189953
  decide +kernel

theorem step119410 : Forces 13 101 11 [1,8,0,4,7,0,0,10,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step119411 : Forces 13 101 11 [1,8,0,4,7,0,0,0,6,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x65344731439882c518828c2),(666,p 0x4d13c6314318824418820c2),(2667,p 0x89e318c)] ?_
  decide +kernel

theorem step64869 : Forces 13 101 10 [1,8,0,4,7,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step119406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119407⟩, True.intro⟩, True.intro⟩, step119408⟩, step119409⟩, step119410⟩, True.intro⟩, step119411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30633 : Forces 13 101 9 [1,8,0,4,7,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64869
  decide +kernel

theorem step30634 : Forces 13 101 9 [1,0,8,4,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step30635 : Forces 13 101 9 [1,0,0,4,7,8,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(968,p 0x32629265324e61072873906962882),(322,p 0xc94a4913c739838a1082),(645,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step64870 : Forces 13 101 10 [1,0,0,4,7,0,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step277699 : Forces 13 101 13 [1,9,0,4,7,0,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step277700 : Forces 13 101 13 [1,9,12,4,7,0,8,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362233 : Forces 13 101 14 [1,9,0,4,7,12,8,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362234 : Forces 13 101 14 [1,9,13,4,7,12,8,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step362235 : Forces 13 101 14 [1,9,0,4,7,12,8,13,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step362236 : Forces 13 101 14 [1,9,0,4,7,12,8,0,6,13,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step277701 : Forces 13 101 13 [1,9,0,4,7,12,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step362233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362235⟩, True.intro⟩, step362236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277702 : Forces 13 101 13 [1,9,0,4,7,0,8,12,6,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(86,p 0x64c5245a9044731439882c518828c2),(86,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step277703 : Forces 13 101 13 [1,9,0,4,7,0,8,0,6,12,2,3] [] Required := by
  refine priced 17 [(1,p 0x325a0e4c8314398834518828c2),(1,p 0x2a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step189954 : Forces 13 101 12 [1,9,0,4,7,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277700⟩, True.intro⟩, True.intro⟩, step277701⟩, True.intro⟩, step277702⟩, True.intro⟩, step277703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119412 : Forces 13 101 11 [1,9,0,4,7,0,8,0,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189954
  decide +kernel

theorem step64871 : Forces 13 101 10 [1,9,0,4,7,0,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119412
  decide +kernel

theorem step64872 : Forces 13 101 10 [1,0,9,4,7,0,8,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step64873 : Forces 13 101 10 [1,0,0,4,7,9,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step64874 : Forces 13 101 10 [1,0,0,4,7,0,8,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step64875 : Forces 13 101 10 [1,0,0,4,7,0,8,0,6,9,2,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step30636 : Forces 13 101 9 [1,0,0,4,7,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64871⟩, step64872⟩, True.intro⟩, True.intro⟩, step64873⟩, True.intro⟩, step64874⟩, True.intro⟩, step64875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30637 : Forces 13 101 9 [1,0,0,4,7,0,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step30638 : Forces 13 101 9 [1,0,0,4,7,0,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(625,p 0xca699062873105962882),(156,p 0xca678e62863105962882),(313,p 0x9a278c628631048e1882),(469,p 0x4d13c631438e1882),(312,p 0x44f3c631438a1082)] ?_
  decide +kernel

theorem step14033 : Forces 13 101 8 [1,0,0,4,7,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30633⟩, step30634⟩, True.intro⟩, True.intro⟩, step30635⟩, step30636⟩, step30637⟩, True.intro⟩, step30638⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
