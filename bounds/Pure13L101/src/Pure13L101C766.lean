import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31553 : Forces 13 101 9 [1,0,0,6,7,0,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step122384 : Forces 13 101 11 [1,8,0,6,7,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122385 : Forces 13 101 11 [1,8,10,6,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195633 : Forces 13 101 12 [1,8,0,6,7,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195634 : Forces 13 101 12 [1,8,11,6,7,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step284631 : Forces 13 101 13 [1,8,0,6,7,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284632 : Forces 13 101 13 [1,8,12,6,7,10,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step284633 : Forces 13 101 13 [1,8,0,6,7,10,11,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step284634 : Forces 13 101 13 [1,8,0,6,7,10,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195635 : Forces 13 101 12 [1,8,0,6,7,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284633⟩, True.intro⟩, step284634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195636 : Forces 13 101 12 [1,8,0,6,7,10,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c834518828c2),(638,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c839841ca2c418820c2)] ?_
  decide +kernel

theorem step195637 : Forces 13 101 12 [1,8,0,6,7,10,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step122386 : Forces 13 101 11 [1,8,0,6,7,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195635⟩, step195636⟩, True.intro⟩, step195637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195638 : Forces 13 101 12 [1,8,0,6,7,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195639 : Forces 13 101 12 [1,8,11,6,7,0,10,0,4,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284635 : Forces 13 101 13 [1,8,0,6,7,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284636 : Forces 13 101 13 [1,8,12,6,7,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step284637 : Forces 13 101 13 [1,8,0,6,7,11,10,12,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step284638 : Forces 13 101 13 [1,8,0,6,7,11,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195640 : Forces 13 101 12 [1,8,0,6,7,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284637⟩, True.intro⟩, step284638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195641 : Forces 13 101 12 [1,8,0,6,7,0,10,11,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step195642 : Forces 13 101 12 [1,8,0,6,7,0,10,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step122387 : Forces 13 101 11 [1,8,0,6,7,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195639⟩, True.intro⟩, True.intro⟩, step195640⟩, True.intro⟩, step195641⟩, True.intro⟩, step195642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122388 : Forces 13 101 11 [1,8,0,6,7,0,0,10,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step122389 : Forces 13 101 11 [1,8,0,6,7,0,0,0,4,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step66822 : Forces 13 101 10 [1,8,0,6,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122385⟩, True.intro⟩, True.intro⟩, step122386⟩, step122387⟩, step122388⟩, True.intro⟩, step122389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31554 : Forces 13 101 9 [1,8,0,6,7,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66822
  decide +kernel

theorem step31555 : Forces 13 101 9 [1,0,8,6,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step31556 : Forces 13 101 9 [1,0,0,6,7,8,0,0,4,0,2,3] [] Required := by
  refine priced 9997 [(952,p 0x32629265324e61072873906962882),(238,p 0x1931492678e730739448a1082),(715,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66823 : Forces 13 101 10 [1,0,0,6,7,0,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step195643 : Forces 13 101 12 [1,9,0,6,7,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195644 : Forces 13 101 12 [1,9,11,6,7,0,8,0,4,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284639 : Forces 13 101 13 [1,9,0,6,7,11,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284640 : Forces 13 101 13 [1,9,12,6,7,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step284641 : Forces 13 101 13 [1,9,0,6,7,11,8,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step284642 : Forces 13 101 13 [1,9,0,6,7,11,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195645 : Forces 13 101 12 [1,9,0,6,7,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284641⟩, True.intro⟩, step284642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195646 : Forces 13 101 12 [1,9,0,6,7,0,8,11,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step195647 : Forces 13 101 12 [1,9,0,6,7,0,8,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step122390 : Forces 13 101 11 [1,9,0,6,7,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195644⟩, True.intro⟩, True.intro⟩, step195645⟩, True.intro⟩, step195646⟩, True.intro⟩, step195647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66824 : Forces 13 101 10 [1,9,0,6,7,0,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122390
  decide +kernel

theorem step66825 : Forces 13 101 10 [1,0,9,6,7,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66826 : Forces 13 101 10 [1,0,0,6,7,9,8,0,4,0,2,3] [] Required := by
  refine priced 41 [(1,p 0x19314932620e290612828941079a3082),(4,p 0x64c524a9283884185922082)] ?_
  decide +kernel

theorem step66827 : Forces 13 101 10 [1,0,0,6,7,0,8,9,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step66828 : Forces 13 101 10 [1,0,0,6,7,0,8,0,4,9,2,3] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step31557 : Forces 13 101 9 [1,0,0,6,7,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66824⟩, step66825⟩, True.intro⟩, True.intro⟩, step66826⟩, True.intro⟩, step66827⟩, True.intro⟩, step66828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31558 : Forces 13 101 9 [1,0,0,6,7,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step31559 : Forces 13 101 9 [1,0,0,6,7,0,0,0,4,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step14270 : Forces 13 101 8 [1,0,0,6,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31554⟩, step31555⟩, True.intro⟩, True.intro⟩, step31556⟩, step31557⟩, step31558⟩, True.intro⟩, step31559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31560 : Forces 13 101 9 [1,0,0,6,0,7,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step122391 : Forces 13 101 11 [1,8,0,6,0,7,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195648 : Forces 13 101 12 [1,8,10,6,0,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195649 : Forces 13 101 12 [1,8,10,6,11,7,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step195650 : Forces 13 101 12 [1,8,10,6,0,7,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step284643 : Forces 13 101 13 [1,8,10,6,0,7,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284644 : Forces 13 101 13 [1,8,10,6,12,7,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step284645 : Forces 13 101 13 [1,8,10,6,0,7,12,11,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284646 : Forces 13 101 13 [1,8,10,6,0,7,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195651 : Forces 13 101 12 [1,8,10,6,0,7,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284644⟩, True.intro⟩, step284645⟩, True.intro⟩, True.intro⟩, step284646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195652 : Forces 13 101 12 [1,8,10,6,0,7,0,0,4,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122392 : Forces 13 101 11 [1,8,10,6,0,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195649⟩, True.intro⟩, step195650⟩, step195651⟩, True.intro⟩, step195652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195653 : Forces 13 101 12 [1,8,0,6,10,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195654 : Forces 13 101 12 [1,8,11,6,10,7,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step284647 : Forces 13 101 13 [1,8,0,6,10,7,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284648 : Forces 13 101 13 [1,8,12,6,10,7,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step284649 : Forces 13 101 13 [1,8,0,6,10,7,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284650 : Forces 13 101 13 [1,8,0,6,10,7,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195655 : Forces 13 101 12 [1,8,0,6,10,7,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284649⟩, True.intro⟩, step284650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284651 : Forces 13 101 13 [1,8,0,6,10,7,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284652 : Forces 13 101 13 [1,8,12,6,10,7,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step284653 : Forces 13 101 13 [1,8,0,6,10,7,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step284654 : Forces 13 101 13 [1,8,0,6,10,7,0,11,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195656 : Forces 13 101 12 [1,8,0,6,10,7,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284653⟩, True.intro⟩, True.intro⟩, step284654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195657 : Forces 13 101 12 [1,8,0,6,10,7,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122393 : Forces 13 101 11 [1,8,0,6,10,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195655⟩, step195656⟩, True.intro⟩, step195657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195658 : Forces 13 101 12 [1,8,0,6,0,7,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195659 : Forces 13 101 12 [1,8,11,6,0,7,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step195660 : Forces 13 101 12 [1,8,0,6,11,7,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step284655 : Forces 13 101 13 [1,8,0,6,0,7,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284656 : Forces 13 101 13 [1,8,12,6,0,7,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step284657 : Forces 13 101 13 [1,8,0,6,12,7,10,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step284658 : Forces 13 101 13 [1,8,0,6,0,7,10,11,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195661 : Forces 13 101 12 [1,8,0,6,0,7,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284656⟩, True.intro⟩, step284657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195662 : Forces 13 101 12 [1,8,0,6,0,7,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122394 : Forces 13 101 11 [1,8,0,6,0,7,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195659⟩, True.intro⟩, step195660⟩, True.intro⟩, True.intro⟩, step195661⟩, True.intro⟩, step195662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195663 : Forces 13 101 12 [1,8,0,6,0,7,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step284659 : Forces 13 101 13 [1,8,11,6,0,7,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284660 : Forces 13 101 13 [1,8,11,6,12,7,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step284661 : Forces 13 101 13 [1,8,11,6,0,7,12,10,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step284662 : Forces 13 101 13 [1,8,11,6,0,7,0,10,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195664 : Forces 13 101 12 [1,8,11,6,0,7,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284660⟩, True.intro⟩, step284661⟩, True.intro⟩, True.intro⟩, step284662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284663 : Forces 13 101 13 [1,8,0,6,11,7,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284664 : Forces 13 101 13 [1,8,12,6,11,7,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step366424 : Forces 13 101 14 [1,8,0,6,11,7,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366425 : Forces 13 101 14 [1,8,13,6,11,7,12,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step366426 : Forces 13 101 14 [1,8,0,6,11,7,12,10,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284665 : Forces 13 101 13 [1,8,0,6,11,7,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284666 : Forces 13 101 13 [1,8,0,6,11,7,0,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195665 : Forces 13 101 12 [1,8,0,6,11,7,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284665⟩, True.intro⟩, True.intro⟩, step284666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284667 : Forces 13 101 13 [1,8,0,6,0,7,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284668 : Forces 13 101 13 [1,8,12,6,0,7,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step284669 : Forces 13 101 13 [1,8,0,6,12,7,11,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step284670 : Forces 13 101 13 [1,8,0,6,0,7,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195666 : Forces 13 101 12 [1,8,0,6,0,7,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284668⟩, True.intro⟩, step284669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195667 : Forces 13 101 12 [1,8,0,6,0,7,0,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122395 : Forces 13 101 11 [1,8,0,6,0,7,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195664⟩, True.intro⟩, step195665⟩, True.intro⟩, step195666⟩, True.intro⟩, True.intro⟩, step195667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122396 : Forces 13 101 11 [1,8,0,6,0,7,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step66829 : Forces 13 101 10 [1,8,0,6,0,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122392⟩, True.intro⟩, step122393⟩, True.intro⟩, step122394⟩, step122395⟩, True.intro⟩, step122396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31561 : Forces 13 101 9 [1,8,0,6,0,7,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66829
  decide +kernel

theorem step31562 : Forces 13 101 9 [1,0,8,6,0,7,0,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925d324e61e314818a3122082),(715,p 0x3262924d324e61e314818a3122082)] ?_
  decide +kernel

theorem step66830 : Forces 13 101 10 [1,0,0,6,8,7,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step195668 : Forces 13 101 12 [1,9,0,6,8,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195669 : Forces 13 101 12 [1,9,11,6,8,7,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step284671 : Forces 13 101 13 [1,9,0,6,8,7,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284672 : Forces 13 101 13 [1,9,12,6,8,7,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step284673 : Forces 13 101 13 [1,9,0,6,8,7,11,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step284674 : Forces 13 101 13 [1,9,0,6,8,7,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step195670 : Forces 13 101 12 [1,9,0,6,8,7,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284673⟩, True.intro⟩, step284674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195671 : Forces 13 101 12 [1,9,0,6,8,7,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195672 : Forces 13 101 12 [1,9,0,6,8,7,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122397 : Forces 13 101 11 [1,9,0,6,8,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195670⟩, step195671⟩, True.intro⟩, step195672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66831 : Forces 13 101 10 [1,9,0,6,8,7,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122397
  decide +kernel

theorem step66832 : Forces 13 101 10 [1,0,9,6,8,7,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step66833 : Forces 13 101 10 [1,0,0,6,8,7,9,0,4,0,2,3] [] Required := by
  refine priced 41 [(1,p 0x19314932620e290612828941079a3082),(4,p 0x64c524a9283884185922082)] ?_
  decide +kernel

theorem step66834 : Forces 13 101 10 [1,0,0,6,8,7,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step66835 : Forces 13 101 10 [1,0,0,6,8,7,0,0,4,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31563 : Forces 13 101 9 [1,0,0,6,8,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66831⟩, step66832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66833⟩, step66834⟩, True.intro⟩, step66835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31564 : Forces 13 101 9 [1,0,0,6,0,7,8,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31565 : Forces 13 101 9 [1,0,0,6,0,7,0,8,4,0,2,3] [] Required := by
  refine priced 10001 [(90,p 0x32629231483261cc4c929079a3082),(541,p 0x32629231482649cc4472906962882),(420,p 0x32629231482649cc3c62905922082),(481,p 0x739c38a1082)] ?_
  decide +kernel

theorem step31566 : Forces 13 101 9 [1,0,0,6,0,7,0,0,4,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14271 : Forces 13 101 8 [1,0,0,6,0,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31561⟩, step31562⟩, True.intro⟩, step31563⟩, True.intro⟩, step31564⟩, step31565⟩, True.intro⟩, step31566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31567 : Forces 13 101 9 [1,0,0,6,0,0,7,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step122398 : Forces 13 101 11 [1,8,0,6,0,0,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step195673 : Forces 13 101 12 [1,8,10,6,0,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step284675 : Forces 13 101 13 [1,8,10,6,11,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284676 : Forces 13 101 13 [1,8,10,6,11,12,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284677 : Forces 13 101 13 [1,8,10,6,11,0,7,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step284678 : Forces 13 101 13 [1,8,10,6,11,0,7,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195674 : Forces 13 101 12 [1,8,10,6,11,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284676⟩, True.intro⟩, step284677⟩, True.intro⟩, step284678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195675 : Forces 13 101 12 [1,8,10,6,0,11,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step195676 : Forces 13 101 12 [1,8,10,6,0,0,7,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step195677 : Forces 13 101 12 [1,8,10,6,0,0,7,0,4,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122399 : Forces 13 101 11 [1,8,10,6,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195674⟩, step195675⟩, True.intro⟩, step195676⟩, True.intro⟩, step195677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195678 : Forces 13 101 12 [1,8,0,6,10,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284679 : Forces 13 101 13 [1,8,11,6,10,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284680 : Forces 13 101 13 [1,8,11,6,10,12,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284681 : Forces 13 101 13 [1,8,11,6,10,0,7,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284682 : Forces 13 101 13 [1,8,11,6,10,0,7,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195679 : Forces 13 101 12 [1,8,11,6,10,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284680⟩, True.intro⟩, step284681⟩, True.intro⟩, step284682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284683 : Forces 13 101 13 [1,8,0,6,10,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284684 : Forces 13 101 13 [1,8,12,6,10,11,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step284685 : Forces 13 101 13 [1,8,0,6,10,11,7,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284686 : Forces 13 101 13 [1,8,0,6,10,11,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195680 : Forces 13 101 12 [1,8,0,6,10,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284685⟩, True.intro⟩, step284686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284687 : Forces 13 101 13 [1,8,0,6,10,0,7,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284688 : Forces 13 101 13 [1,8,12,6,10,0,7,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step284689 : Forces 13 101 13 [1,8,0,6,10,12,7,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step284690 : Forces 13 101 13 [1,8,0,6,10,0,7,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 11 18 ?_
  decide +kernel

theorem step195681 : Forces 13 101 12 [1,8,0,6,10,0,7,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284688⟩, True.intro⟩, True.intro⟩, step284689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195682 : Forces 13 101 12 [1,8,0,6,10,0,7,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122400 : Forces 13 101 11 [1,8,0,6,10,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195679⟩, True.intro⟩, True.intro⟩, step195680⟩, True.intro⟩, step195681⟩, True.intro⟩, step195682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195683 : Forces 13 101 12 [1,8,0,6,0,10,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195684 : Forces 13 101 12 [1,8,11,6,0,10,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step195685 : Forces 13 101 12 [1,8,0,6,11,10,7,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step284691 : Forces 13 101 13 [1,8,0,6,0,10,7,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284692 : Forces 13 101 13 [1,8,12,6,0,10,7,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step284693 : Forces 13 101 13 [1,8,0,6,12,10,7,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step284694 : Forces 13 101 13 [1,8,0,6,0,10,7,11,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195686 : Forces 13 101 12 [1,8,0,6,0,10,7,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284692⟩, True.intro⟩, step284693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195687 : Forces 13 101 12 [1,8,0,6,0,10,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122401 : Forces 13 101 11 [1,8,0,6,0,10,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195684⟩, True.intro⟩, step195685⟩, True.intro⟩, True.intro⟩, step195686⟩, True.intro⟩, step195687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195688 : Forces 13 101 12 [1,8,0,6,0,0,7,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195689 : Forces 13 101 12 [1,8,11,6,0,0,7,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step195690 : Forces 13 101 12 [1,8,0,6,11,0,7,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step284695 : Forces 13 101 13 [1,8,0,6,0,11,7,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284696 : Forces 13 101 13 [1,8,12,6,0,11,7,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step284697 : Forces 13 101 13 [1,8,0,6,12,11,7,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step284698 : Forces 13 101 13 [1,8,0,6,0,11,7,10,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step195691 : Forces 13 101 12 [1,8,0,6,0,11,7,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284696⟩, True.intro⟩, step284697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195692 : Forces 13 101 12 [1,8,0,6,0,0,7,10,4,11,2,3] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step122402 : Forces 13 101 11 [1,8,0,6,0,0,7,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195689⟩, True.intro⟩, step195690⟩, step195691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122403 : Forces 13 101 11 [1,8,0,6,0,0,7,0,4,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66836 : Forces 13 101 10 [1,8,0,6,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122399⟩, True.intro⟩, step122400⟩, step122401⟩, True.intro⟩, step122402⟩, True.intro⟩, step122403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31568 : Forces 13 101 9 [1,8,0,6,0,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66836
  decide +kernel

theorem step66837 : Forces 13 101 10 [1,0,8,6,0,0,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step195693 : Forces 13 101 12 [1,9,8,6,0,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step195694 : Forces 13 101 12 [1,9,8,6,11,0,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step195695 : Forces 13 101 12 [1,9,8,6,0,11,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step195696 : Forces 13 101 12 [1,9,8,6,0,0,7,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step195697 : Forces 13 101 12 [1,9,8,6,0,0,7,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122404 : Forces 13 101 11 [1,9,8,6,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195694⟩, step195695⟩, True.intro⟩, step195696⟩, True.intro⟩, step195697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66838 : Forces 13 101 10 [1,9,8,6,0,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122404
  decide +kernel

theorem step66839 : Forces 13 101 10 [1,0,8,6,9,0,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66840 : Forces 13 101 10 [1,0,8,6,0,9,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66841 : Forces 13 101 10 [1,0,8,6,0,0,7,9,4,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x19314918a40b51c9a2394818a3162882),(1,p 0x64c52499e314814a3122082)] ?_
  decide +kernel

theorem step66842 : Forces 13 101 10 [1,0,8,6,0,0,7,0,4,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31569 : Forces 13 101 9 [1,0,8,6,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66838⟩, True.intro⟩, True.intro⟩, step66839⟩, step66840⟩, True.intro⟩, step66841⟩, True.intro⟩, step66842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66843 : Forces 13 101 10 [1,0,0,6,8,0,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step195698 : Forces 13 101 12 [1,9,0,6,8,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195699 : Forces 13 101 12 [1,9,11,6,8,0,7,0,4,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284699 : Forces 13 101 13 [1,9,0,6,8,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284700 : Forces 13 101 13 [1,9,12,6,8,11,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step284701 : Forces 13 101 13 [1,9,0,6,8,11,7,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step284702 : Forces 13 101 13 [1,9,0,6,8,11,7,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step195700 : Forces 13 101 12 [1,9,0,6,8,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284701⟩, True.intro⟩, step284702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195701 : Forces 13 101 12 [1,9,0,6,8,0,7,11,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step195702 : Forces 13 101 12 [1,9,0,6,8,0,7,0,4,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step122405 : Forces 13 101 11 [1,9,0,6,8,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195699⟩, True.intro⟩, True.intro⟩, step195700⟩, True.intro⟩, step195701⟩, True.intro⟩, step195702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66844 : Forces 13 101 10 [1,9,0,6,8,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122405
  decide +kernel

theorem step66845 : Forces 13 101 10 [1,0,9,6,8,0,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66846 : Forces 13 101 10 [1,0,0,6,8,9,7,0,4,0,2,3] [] Required := by
  refine priced 41 [(1,p 0x19314932620e290612828941079a3082),(4,p 0x64c524a9283884185922082)] ?_
  decide +kernel

theorem step66847 : Forces 13 101 10 [1,0,0,6,8,0,7,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66848 : Forces 13 101 10 [1,0,0,6,8,0,7,0,4,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31570 : Forces 13 101 9 [1,0,0,6,8,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66844⟩, step66845⟩, True.intro⟩, True.intro⟩, step66846⟩, True.intro⟩, step66847⟩, True.intro⟩, step66848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31571 : Forces 13 101 9 [1,0,0,6,0,8,7,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31572 : Forces 13 101 9 [1,0,0,6,0,0,7,8,4,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31573 : Forces 13 101 9 [1,0,0,6,0,0,7,0,4,8,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14272 : Forces 13 101 8 [1,0,0,6,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31568⟩, step31569⟩, True.intro⟩, step31570⟩, step31571⟩, True.intro⟩, step31572⟩, True.intro⟩, step31573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14273 : Forces 13 101 8 [1,0,0,6,0,0,0,7,4,0,2,3] [] Required := by
  refine priced 10002 [(556,p 0x64c52462905534472906962882),(555,p 0x64c5245a904d33c62905922082),(556,p 0xf34529438a1082)] ?_
  decide +kernel

theorem step14274 : Forces 13 101 8 [1,0,0,6,0,0,0,0,4,7,2,3] [] Required := by
  refine priced 10000 [(714,p 0x194d13c72906922082),(1429,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step14275 : Forces 13 101 8 [1,0,0,0,6,0,0,0,4,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
