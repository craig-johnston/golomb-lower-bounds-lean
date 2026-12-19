import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66908 : Forces 13 101 10 [1,7,0,0,0,6,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step122498 : Forces 13 101 11 [1,7,9,0,0,6,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step195887 : Forces 13 101 12 [1,7,9,10,0,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195888 : Forces 13 101 12 [1,7,9,10,11,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step195889 : Forces 13 101 12 [1,7,9,10,0,6,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step284931 : Forces 13 101 13 [1,7,9,10,0,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366463 : Forces 13 101 14 [1,7,9,10,12,6,0,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366464 : Forces 13 101 14 [1,7,9,10,12,6,13,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step366465 : Forces 13 101 14 [1,7,9,10,12,6,0,11,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284932 : Forces 13 101 13 [1,7,9,10,12,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366464⟩, True.intro⟩, True.intro⟩, step366465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284933 : Forces 13 101 13 [1,7,9,10,0,6,12,11,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step284934 : Forces 13 101 13 [1,7,9,10,0,6,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195890 : Forces 13 101 12 [1,7,9,10,0,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284932⟩, True.intro⟩, step284933⟩, True.intro⟩, True.intro⟩, step284934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195891 : Forces 13 101 12 [1,7,9,10,0,6,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122499 : Forces 13 101 11 [1,7,9,10,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195888⟩, True.intro⟩, step195889⟩, step195890⟩, True.intro⟩, step195891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122500 : Forces 13 101 11 [1,7,9,0,10,6,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step122501 : Forces 13 101 11 [1,7,9,0,0,6,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step195892 : Forces 13 101 12 [1,7,9,0,0,6,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step284935 : Forces 13 101 13 [1,7,9,11,0,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366466 : Forces 13 101 14 [1,7,9,11,12,6,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366467 : Forces 13 101 14 [1,7,9,11,12,6,13,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366468 : Forces 13 101 14 [1,7,9,11,12,6,0,10,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284936 : Forces 13 101 13 [1,7,9,11,12,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366467⟩, True.intro⟩, True.intro⟩, step366468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284937 : Forces 13 101 13 [1,7,9,11,0,6,12,10,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step284938 : Forces 13 101 13 [1,7,9,11,0,6,0,10,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195893 : Forces 13 101 12 [1,7,9,11,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284936⟩, True.intro⟩, step284937⟩, True.intro⟩, True.intro⟩, step284938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195894 : Forces 13 101 12 [1,7,9,0,11,6,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step195895 : Forces 13 101 12 [1,7,9,0,0,6,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step195896 : Forces 13 101 12 [1,7,9,0,0,6,0,10,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122502 : Forces 13 101 11 [1,7,9,0,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195893⟩, step195894⟩, True.intro⟩, step195895⟩, True.intro⟩, True.intro⟩, step195896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122503 : Forces 13 101 11 [1,7,9,0,0,6,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 8 11 16 ?_
  decide +kernel

theorem step66909 : Forces 13 101 10 [1,7,9,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122499⟩, step122500⟩, True.intro⟩, step122501⟩, step122502⟩, True.intro⟩, step122503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122504 : Forces 13 101 11 [1,7,0,9,0,6,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195897 : Forces 13 101 12 [1,7,10,9,0,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195898 : Forces 13 101 12 [1,7,10,9,11,6,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step195899 : Forces 13 101 12 [1,7,10,9,0,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step284939 : Forces 13 101 13 [1,7,10,9,0,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284940 : Forces 13 101 13 [1,7,10,9,12,6,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step284941 : Forces 13 101 13 [1,7,10,9,0,6,12,11,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step284942 : Forces 13 101 13 [1,7,10,9,0,6,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195900 : Forces 13 101 12 [1,7,10,9,0,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284940⟩, True.intro⟩, step284941⟩, True.intro⟩, True.intro⟩, step284942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195901 : Forces 13 101 12 [1,7,10,9,0,6,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122505 : Forces 13 101 11 [1,7,10,9,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195898⟩, True.intro⟩, step195899⟩, step195900⟩, True.intro⟩, step195901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195902 : Forces 13 101 12 [1,7,0,9,10,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195903 : Forces 13 101 12 [1,7,11,9,10,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step284943 : Forces 13 101 13 [1,7,0,9,10,6,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284944 : Forces 13 101 13 [1,7,12,9,10,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step284945 : Forces 13 101 13 [1,7,0,9,10,6,11,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step284946 : Forces 13 101 13 [1,7,0,9,10,6,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195904 : Forces 13 101 12 [1,7,0,9,10,6,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284945⟩, True.intro⟩, step284946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284947 : Forces 13 101 13 [1,7,0,9,10,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284948 : Forces 13 101 13 [1,7,12,9,10,6,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step366469 : Forces 13 101 14 [1,7,0,9,10,6,12,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366470 : Forces 13 101 14 [1,7,13,9,10,6,12,11,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step366471 : Forces 13 101 14 [1,7,0,9,10,6,12,11,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284949 : Forces 13 101 13 [1,7,0,9,10,6,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284950 : Forces 13 101 13 [1,7,0,9,10,6,0,11,4,12,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step195905 : Forces 13 101 12 [1,7,0,9,10,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284949⟩, True.intro⟩, True.intro⟩, step284950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195906 : Forces 13 101 12 [1,7,0,9,10,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122506 : Forces 13 101 11 [1,7,0,9,10,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195904⟩, step195905⟩, True.intro⟩, step195906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195907 : Forces 13 101 12 [1,7,0,9,0,6,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step284951 : Forces 13 101 13 [1,7,11,9,0,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284952 : Forces 13 101 13 [1,7,11,9,12,6,10,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step284953 : Forces 13 101 13 [1,7,11,9,0,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step284954 : Forces 13 101 13 [1,7,11,9,0,6,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195908 : Forces 13 101 12 [1,7,11,9,0,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284952⟩, True.intro⟩, True.intro⟩, step284953⟩, True.intro⟩, step284954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284955 : Forces 13 101 13 [1,7,0,9,11,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284956 : Forces 13 101 13 [1,7,12,9,11,6,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step284957 : Forces 13 101 13 [1,7,0,9,11,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step284958 : Forces 13 101 13 [1,7,0,9,11,6,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195909 : Forces 13 101 12 [1,7,0,9,11,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284957⟩, True.intro⟩, step284958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284959 : Forces 13 101 13 [1,7,0,9,0,6,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284960 : Forces 13 101 13 [1,7,12,9,0,6,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284961 : Forces 13 101 13 [1,7,0,9,12,6,10,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284962 : Forces 13 101 13 [1,7,0,9,0,6,10,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step195910 : Forces 13 101 12 [1,7,0,9,0,6,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284960⟩, True.intro⟩, step284961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195911 : Forces 13 101 12 [1,7,0,9,0,6,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122507 : Forces 13 101 11 [1,7,0,9,0,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195908⟩, True.intro⟩, step195909⟩, True.intro⟩, True.intro⟩, step195910⟩, True.intro⟩, step195911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195912 : Forces 13 101 12 [1,7,0,9,0,6,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step284963 : Forces 13 101 13 [1,7,11,9,0,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284964 : Forces 13 101 13 [1,7,11,9,12,6,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step284965 : Forces 13 101 13 [1,7,11,9,0,6,12,10,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step284966 : Forces 13 101 13 [1,7,11,9,0,6,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195913 : Forces 13 101 12 [1,7,11,9,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284964⟩, True.intro⟩, step284965⟩, True.intro⟩, True.intro⟩, step284966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284967 : Forces 13 101 13 [1,7,0,9,11,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284968 : Forces 13 101 13 [1,7,12,9,11,6,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step284969 : Forces 13 101 13 [1,7,0,9,11,6,12,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284970 : Forces 13 101 13 [1,7,0,9,11,6,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195914 : Forces 13 101 12 [1,7,0,9,11,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284969⟩, True.intro⟩, True.intro⟩, step284970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284971 : Forces 13 101 13 [1,7,0,9,0,6,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284972 : Forces 13 101 13 [1,7,12,9,0,6,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284973 : Forces 13 101 13 [1,7,0,9,12,6,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284974 : Forces 13 101 13 [1,7,0,9,0,6,11,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195915 : Forces 13 101 12 [1,7,0,9,0,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284972⟩, True.intro⟩, step284973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195916 : Forces 13 101 12 [1,7,0,9,0,6,0,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122508 : Forces 13 101 11 [1,7,0,9,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195913⟩, True.intro⟩, step195914⟩, True.intro⟩, step195915⟩, True.intro⟩, True.intro⟩, step195916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122509 : Forces 13 101 11 [1,7,0,9,0,6,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step66910 : Forces 13 101 10 [1,7,0,9,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122505⟩, True.intro⟩, step122506⟩, True.intro⟩, step122507⟩, step122508⟩, True.intro⟩, step122509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122510 : Forces 13 101 11 [1,7,0,0,9,6,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step195917 : Forces 13 101 12 [1,7,10,0,9,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step284975 : Forces 13 101 13 [1,7,10,11,9,6,0,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step284976 : Forces 13 101 13 [1,7,10,11,9,6,12,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284977 : Forces 13 101 13 [1,7,10,11,9,6,0,12,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step284978 : Forces 13 101 13 [1,7,10,11,9,6,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195918 : Forces 13 101 12 [1,7,10,11,9,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284976⟩, step284977⟩, True.intro⟩, step284978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195919 : Forces 13 101 12 [1,7,10,0,9,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step195920 : Forces 13 101 12 [1,7,10,0,9,6,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195921 : Forces 13 101 12 [1,7,10,0,9,6,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122511 : Forces 13 101 11 [1,7,10,0,9,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195918⟩, True.intro⟩, True.intro⟩, step195919⟩, step195920⟩, True.intro⟩, step195921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195922 : Forces 13 101 12 [1,7,0,10,9,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195923 : Forces 13 101 12 [1,7,11,10,9,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step284979 : Forces 13 101 13 [1,7,0,10,9,6,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284980 : Forces 13 101 13 [1,7,12,10,9,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step366472 : Forces 13 101 14 [1,7,0,10,9,6,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366473 : Forces 13 101 14 [1,7,13,10,9,6,11,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step366474 : Forces 13 101 14 [1,7,0,10,9,6,11,12,4,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step284981 : Forces 13 101 13 [1,7,0,10,9,6,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284982 : Forces 13 101 13 [1,7,0,10,9,6,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195924 : Forces 13 101 12 [1,7,0,10,9,6,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284981⟩, True.intro⟩, step284982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195925 : Forces 13 101 12 [1,7,0,10,9,6,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195926 : Forces 13 101 12 [1,7,0,10,9,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122512 : Forces 13 101 11 [1,7,0,10,9,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195924⟩, step195925⟩, True.intro⟩, step195926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195927 : Forces 13 101 12 [1,7,0,0,9,6,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step284983 : Forces 13 101 13 [1,7,11,0,9,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366475 : Forces 13 101 14 [1,7,11,12,9,6,10,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366476 : Forces 13 101 14 [1,7,11,12,9,6,10,13,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step366477 : Forces 13 101 14 [1,7,11,12,9,6,10,0,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step284984 : Forces 13 101 13 [1,7,11,12,9,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366476⟩, True.intro⟩, step366477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284985 : Forces 13 101 13 [1,7,11,0,9,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step284986 : Forces 13 101 13 [1,7,11,0,9,6,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195928 : Forces 13 101 12 [1,7,11,0,9,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284985⟩, True.intro⟩, step284986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284987 : Forces 13 101 13 [1,7,0,11,9,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284988 : Forces 13 101 13 [1,7,12,11,9,6,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step284989 : Forces 13 101 13 [1,7,0,11,9,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step284990 : Forces 13 101 13 [1,7,0,11,9,6,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step195929 : Forces 13 101 12 [1,7,0,11,9,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284989⟩, True.intro⟩, step284990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195930 : Forces 13 101 12 [1,7,0,0,9,6,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195931 : Forces 13 101 12 [1,7,0,0,9,6,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122513 : Forces 13 101 11 [1,7,0,0,9,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195928⟩, step195929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195930⟩, True.intro⟩, step195931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195932 : Forces 13 101 12 [1,7,0,0,9,6,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step284991 : Forces 13 101 13 [1,7,11,0,9,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step366478 : Forces 13 101 14 [1,7,11,12,9,6,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366479 : Forces 13 101 14 [1,7,11,12,9,6,13,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step366480 : Forces 13 101 14 [1,7,11,12,9,6,0,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step284992 : Forces 13 101 13 [1,7,11,12,9,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366479⟩, True.intro⟩, True.intro⟩, step366480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284993 : Forces 13 101 13 [1,7,11,0,9,6,12,10,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step284994 : Forces 13 101 13 [1,7,11,0,9,6,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195933 : Forces 13 101 12 [1,7,11,0,9,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284992⟩, True.intro⟩, True.intro⟩, step284993⟩, True.intro⟩, True.intro⟩, step284994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284995 : Forces 13 101 13 [1,7,0,11,9,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284996 : Forces 13 101 13 [1,7,12,11,9,6,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step284997 : Forces 13 101 13 [1,7,0,11,9,6,12,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284998 : Forces 13 101 13 [1,7,0,11,9,6,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195934 : Forces 13 101 12 [1,7,0,11,9,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284997⟩, True.intro⟩, True.intro⟩, step284998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284999 : Forces 13 101 13 [1,7,0,0,9,6,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step366481 : Forces 13 101 14 [1,7,12,0,9,6,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366482 : Forces 13 101 14 [1,7,12,13,9,6,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step366483 : Forces 13 101 14 [1,7,12,0,9,6,11,10,4,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step285000 : Forces 13 101 13 [1,7,12,0,9,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285001 : Forces 13 101 13 [1,7,0,12,9,6,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step285002 : Forces 13 101 13 [1,7,0,0,9,6,11,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195935 : Forces 13 101 12 [1,7,0,0,9,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285000⟩, step285001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195936 : Forces 13 101 12 [1,7,0,0,9,6,0,10,4,11,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122514 : Forces 13 101 11 [1,7,0,0,9,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195933⟩, step195934⟩, True.intro⟩, True.intro⟩, step195935⟩, True.intro⟩, True.intro⟩, step195936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122515 : Forces 13 101 11 [1,7,0,0,9,6,0,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66911 : Forces 13 101 10 [1,7,0,0,9,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122511⟩, step122512⟩, True.intro⟩, True.intro⟩, step122513⟩, step122514⟩, True.intro⟩, step122515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122516 : Forces 13 101 11 [1,7,0,0,0,6,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step195937 : Forces 13 101 12 [1,7,10,0,0,6,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step285003 : Forces 13 101 13 [1,7,10,11,0,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285004 : Forces 13 101 13 [1,7,10,11,12,6,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step285005 : Forces 13 101 13 [1,7,10,11,0,6,9,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step285006 : Forces 13 101 13 [1,7,10,11,0,6,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195938 : Forces 13 101 12 [1,7,10,11,0,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285004⟩, True.intro⟩, True.intro⟩, step285005⟩, True.intro⟩, step285006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195939 : Forces 13 101 12 [1,7,10,0,11,6,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step195940 : Forces 13 101 12 [1,7,10,0,0,6,9,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step195941 : Forces 13 101 12 [1,7,10,0,0,6,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122517 : Forces 13 101 11 [1,7,10,0,0,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195938⟩, step195939⟩, True.intro⟩, True.intro⟩, step195940⟩, True.intro⟩, step195941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195942 : Forces 13 101 12 [1,7,0,10,0,6,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285007 : Forces 13 101 13 [1,7,11,10,0,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285008 : Forces 13 101 13 [1,7,11,10,12,6,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step285009 : Forces 13 101 13 [1,7,11,10,0,6,9,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step285010 : Forces 13 101 13 [1,7,11,10,0,6,9,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step195943 : Forces 13 101 12 [1,7,11,10,0,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285008⟩, True.intro⟩, True.intro⟩, step285009⟩, True.intro⟩, step285010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285011 : Forces 13 101 13 [1,7,0,10,11,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step366484 : Forces 13 101 14 [1,7,12,10,11,6,9,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366485 : Forces 13 101 14 [1,7,12,10,11,6,9,13,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step366486 : Forces 13 101 14 [1,7,12,10,11,6,9,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step285012 : Forces 13 101 13 [1,7,12,10,11,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366485⟩, True.intro⟩, step366486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285013 : Forces 13 101 13 [1,7,0,10,11,6,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step285014 : Forces 13 101 13 [1,7,0,10,11,6,9,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195944 : Forces 13 101 12 [1,7,0,10,11,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285013⟩, True.intro⟩, step285014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195945 : Forces 13 101 12 [1,7,0,10,0,6,9,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step195946 : Forces 13 101 12 [1,7,0,10,0,6,9,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122518 : Forces 13 101 11 [1,7,0,10,0,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195943⟩, True.intro⟩, step195944⟩, True.intro⟩, True.intro⟩, step195945⟩, True.intro⟩, step195946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195947 : Forces 13 101 12 [1,7,0,0,10,6,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step285015 : Forces 13 101 13 [1,7,11,0,10,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366487 : Forces 13 101 14 [1,7,11,12,10,6,9,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366488 : Forces 13 101 14 [1,7,11,12,10,6,9,13,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step366489 : Forces 13 101 14 [1,7,11,12,10,6,9,0,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step285016 : Forces 13 101 13 [1,7,11,12,10,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366488⟩, True.intro⟩, step366489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285017 : Forces 13 101 13 [1,7,11,0,10,6,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step285018 : Forces 13 101 13 [1,7,11,0,10,6,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195948 : Forces 13 101 12 [1,7,11,0,10,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285017⟩, True.intro⟩, step285018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285019 : Forces 13 101 13 [1,7,0,11,10,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step366490 : Forces 13 101 14 [1,7,12,11,10,6,9,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412873 : Forces 13 101 15 [1,7,12,11,10,6,9,13,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step412874 : Forces 13 101 15 [1,7,12,11,10,6,9,13,4,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step366491 : Forces 13 101 14 [1,7,12,11,10,6,9,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step412873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366492 : Forces 13 101 14 [1,7,12,11,10,6,9,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step285020 : Forces 13 101 13 [1,7,12,11,10,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366491⟩, True.intro⟩, step366492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285021 : Forces 13 101 13 [1,7,0,11,10,6,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step285022 : Forces 13 101 13 [1,7,0,11,10,6,9,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195949 : Forces 13 101 12 [1,7,0,11,10,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285021⟩, True.intro⟩, step285022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195950 : Forces 13 101 12 [1,7,0,0,10,6,9,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step195951 : Forces 13 101 12 [1,7,0,0,10,6,9,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122519 : Forces 13 101 11 [1,7,0,0,10,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195948⟩, step195949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195950⟩, True.intro⟩, step195951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195952 : Forces 13 101 12 [1,7,0,0,0,6,9,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195953 : Forces 13 101 12 [1,7,11,0,0,6,9,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step285023 : Forces 13 101 13 [1,7,0,11,0,6,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285024 : Forces 13 101 13 [1,7,12,11,0,6,9,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step285025 : Forces 13 101 13 [1,7,0,11,12,6,9,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step285026 : Forces 13 101 13 [1,7,0,11,0,6,9,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195954 : Forces 13 101 12 [1,7,0,11,0,6,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285024⟩, True.intro⟩, step285025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285027 : Forces 13 101 13 [1,7,0,0,11,6,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step285028 : Forces 13 101 13 [1,7,12,0,11,6,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step285029 : Forces 13 101 13 [1,7,0,12,11,6,9,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step285030 : Forces 13 101 13 [1,7,0,0,11,6,9,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195955 : Forces 13 101 12 [1,7,0,0,11,6,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285028⟩, step285029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195956 : Forces 13 101 12 [1,7,0,0,0,6,9,10,4,11,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122520 : Forces 13 101 11 [1,7,0,0,0,6,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195953⟩, step195954⟩, step195955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122521 : Forces 13 101 11 [1,7,0,0,0,6,9,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66912 : Forces 13 101 10 [1,7,0,0,0,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122517⟩, step122518⟩, step122519⟩, True.intro⟩, True.intro⟩, step122520⟩, True.intro⟩, step122521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122522 : Forces 13 101 11 [1,7,0,0,0,6,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step195957 : Forces 13 101 12 [1,7,10,0,0,6,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step285031 : Forces 13 101 13 [1,7,10,11,0,6,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step285032 : Forces 13 101 13 [1,7,10,11,12,6,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step285033 : Forces 13 101 13 [1,7,10,11,0,6,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step285034 : Forces 13 101 13 [1,7,10,11,0,6,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195958 : Forces 13 101 12 [1,7,10,11,0,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285032⟩, True.intro⟩, step285033⟩, True.intro⟩, True.intro⟩, step285034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195959 : Forces 13 101 12 [1,7,10,0,11,6,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step195960 : Forces 13 101 12 [1,7,10,0,0,6,11,9,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step195961 : Forces 13 101 12 [1,7,10,0,0,6,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122523 : Forces 13 101 11 [1,7,10,0,0,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195958⟩, step195959⟩, True.intro⟩, step195960⟩, True.intro⟩, True.intro⟩, step195961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195962 : Forces 13 101 12 [1,7,0,10,0,6,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285035 : Forces 13 101 13 [1,7,11,10,0,6,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step285036 : Forces 13 101 13 [1,7,11,10,12,6,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step285037 : Forces 13 101 13 [1,7,11,10,0,6,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step285038 : Forces 13 101 13 [1,7,11,10,0,6,0,9,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step195963 : Forces 13 101 12 [1,7,11,10,0,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285036⟩, True.intro⟩, step285037⟩, True.intro⟩, True.intro⟩, step285038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285039 : Forces 13 101 13 [1,7,0,10,11,6,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step412875 : Forces 13 101 15 [1,7,12,10,11,6,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412876 : Forces 13 101 15 [1,7,12,10,11,6,14,9,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412877 : Forces 13 101 15 [1,7,12,10,11,6,0,9,4,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step366493 : Forces 13 101 14 [1,7,12,10,11,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412876⟩, True.intro⟩, True.intro⟩, step412877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285040 : Forces 13 101 13 [1,7,12,10,11,6,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366493
  decide +kernel

theorem step285041 : Forces 13 101 13 [1,7,0,10,11,6,12,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step285042 : Forces 13 101 13 [1,7,0,10,11,6,0,9,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195964 : Forces 13 101 12 [1,7,0,10,11,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285041⟩, True.intro⟩, True.intro⟩, step285042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285043 : Forces 13 101 13 [1,7,0,10,0,6,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285044 : Forces 13 101 13 [1,7,12,10,0,6,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step412878 : Forces 13 101 15 [1,7,0,10,12,6,11,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412879 : Forces 13 101 15 [1,7,14,10,12,6,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412880 : Forces 13 101 15 [1,7,0,10,12,6,11,9,4,14,2,3] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step366494 : Forces 13 101 14 [1,7,0,10,12,6,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285045 : Forces 13 101 13 [1,7,0,10,12,6,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366494
  decide +kernel

theorem step285046 : Forces 13 101 13 [1,7,0,10,0,6,11,9,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195965 : Forces 13 101 12 [1,7,0,10,0,6,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285044⟩, True.intro⟩, step285045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195966 : Forces 13 101 12 [1,7,0,10,0,6,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122524 : Forces 13 101 11 [1,7,0,10,0,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195963⟩, True.intro⟩, step195964⟩, True.intro⟩, step195965⟩, True.intro⟩, True.intro⟩, step195966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195967 : Forces 13 101 12 [1,7,0,0,10,6,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step285047 : Forces 13 101 13 [1,7,11,0,10,6,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412881 : Forces 13 101 15 [1,7,11,12,10,6,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412882 : Forces 13 101 15 [1,7,11,12,10,6,14,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step412883 : Forces 13 101 15 [1,7,11,12,10,6,0,9,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366495 : Forces 13 101 14 [1,7,11,12,10,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412882⟩, True.intro⟩, True.intro⟩, step412883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285048 : Forces 13 101 13 [1,7,11,12,10,6,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366495
  decide +kernel

theorem step285049 : Forces 13 101 13 [1,7,11,0,10,6,12,9,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step285050 : Forces 13 101 13 [1,7,11,0,10,6,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195968 : Forces 13 101 12 [1,7,11,0,10,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285048⟩, True.intro⟩, True.intro⟩, step285049⟩, True.intro⟩, True.intro⟩, step285050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285051 : Forces 13 101 13 [1,7,0,11,10,6,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step412884 : Forces 13 101 15 [1,7,12,11,10,6,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412885 : Forces 13 101 15 [1,7,12,11,10,6,14,9,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412886 : Forces 13 101 15 [1,7,12,11,10,6,0,9,4,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step366496 : Forces 13 101 14 [1,7,12,11,10,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412885⟩, True.intro⟩, True.intro⟩, step412886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285052 : Forces 13 101 13 [1,7,12,11,10,6,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366496
  decide +kernel

theorem step285053 : Forces 13 101 13 [1,7,0,11,10,6,12,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step285054 : Forces 13 101 13 [1,7,0,11,10,6,0,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195969 : Forces 13 101 12 [1,7,0,11,10,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285053⟩, True.intro⟩, True.intro⟩, step285054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285055 : Forces 13 101 13 [1,7,0,0,10,6,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step285056 : Forces 13 101 13 [1,7,12,0,10,6,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step412887 : Forces 13 101 15 [1,7,0,12,10,6,11,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412888 : Forces 13 101 15 [1,7,14,12,10,6,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step412889 : Forces 13 101 15 [1,7,0,12,10,6,11,9,4,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step366497 : Forces 13 101 14 [1,7,0,12,10,6,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285057 : Forces 13 101 13 [1,7,0,12,10,6,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366497
  decide +kernel

theorem step285058 : Forces 13 101 13 [1,7,0,0,10,6,11,9,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195970 : Forces 13 101 12 [1,7,0,0,10,6,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285056⟩, step285057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195971 : Forces 13 101 12 [1,7,0,0,10,6,0,9,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122525 : Forces 13 101 11 [1,7,0,0,10,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195968⟩, step195969⟩, True.intro⟩, True.intro⟩, step195970⟩, True.intro⟩, True.intro⟩, step195971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195972 : Forces 13 101 12 [1,7,0,0,0,6,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195973 : Forces 13 101 12 [1,7,11,0,0,6,10,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step285059 : Forces 13 101 13 [1,7,0,11,0,6,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285060 : Forces 13 101 13 [1,7,12,11,0,6,10,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step285061 : Forces 13 101 13 [1,7,0,11,12,6,10,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step285062 : Forces 13 101 13 [1,7,0,11,0,6,10,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step195974 : Forces 13 101 12 [1,7,0,11,0,6,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285060⟩, True.intro⟩, step285061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285063 : Forces 13 101 13 [1,7,0,0,11,6,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step285064 : Forces 13 101 13 [1,7,12,0,11,6,10,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step285065 : Forces 13 101 13 [1,7,0,12,11,6,10,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step285066 : Forces 13 101 13 [1,7,0,0,11,6,10,9,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195975 : Forces 13 101 12 [1,7,0,0,11,6,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285064⟩, step285065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195976 : Forces 13 101 12 [1,7,0,0,0,6,10,9,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122526 : Forces 13 101 11 [1,7,0,0,0,6,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195973⟩, step195974⟩, step195975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122527 : Forces 13 101 11 [1,7,0,0,0,6,0,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step66913 : Forces 13 101 10 [1,7,0,0,0,6,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122523⟩, step122524⟩, step122525⟩, True.intro⟩, step122526⟩, True.intro⟩, True.intro⟩, step122527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66914 : Forces 13 101 10 [1,7,0,0,0,6,0,0,4,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step31603 : Forces 13 101 9 [1,7,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66909⟩, step66910⟩, step66911⟩, True.intro⟩, step66912⟩, step66913⟩, True.intro⟩, step66914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14284 : Forces 13 101 8 [1,7,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31603
  decide +kernel

end Pure13L101
