import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62563 : Forces 13 101 10 [1,3,0,5,0,0,7,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62564 : Forces 13 101 10 [1,3,9,5,0,0,7,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step62565 : Forces 13 101 10 [1,3,0,5,9,0,7,0,0,0,2,6] [] Required := by
  refine priced 10000 [(556,p 0x32cae4a0e4c831439882c518828c2),(555,p 0x32cae4a0e44831439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step115240 : Forces 13 101 11 [1,3,0,5,0,9,7,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115241 : Forces 13 101 11 [1,3,10,5,0,9,7,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step182928 : Forces 13 101 12 [1,3,0,5,10,9,7,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step182929 : Forces 13 101 12 [1,3,11,5,10,9,7,0,0,0,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step270730 : Forces 13 101 13 [1,3,0,5,10,9,7,11,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step270731 : Forces 13 101 13 [1,3,12,5,10,9,7,11,0,0,2,6] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step270732 : Forces 13 101 13 [1,3,0,5,10,9,7,11,12,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step359202 : Forces 13 101 14 [1,3,0,5,10,9,7,11,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359203 : Forces 13 101 14 [1,3,13,5,10,9,7,11,0,12,2,6] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step359204 : Forces 13 101 14 [1,3,0,5,10,9,7,11,13,12,2,6] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step270733 : Forces 13 101 13 [1,3,0,5,10,9,7,11,0,12,2,6] [] Required := by
  refine splitGap ?_ step359202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182930 : Forces 13 101 12 [1,3,0,5,10,9,7,11,0,0,2,6] [] Required := by
  refine splitGap ?_ step270730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270732⟩, step270733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270734 : Forces 13 101 13 [1,3,0,5,10,9,7,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270735 : Forces 13 101 13 [1,3,12,5,10,9,7,0,11,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step270736 : Forces 13 101 13 [1,3,0,5,10,9,7,12,11,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step270737 : Forces 13 101 13 [1,3,0,5,10,9,7,0,11,12,2,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step182931 : Forces 13 101 12 [1,3,0,5,10,9,7,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step270734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270736⟩, True.intro⟩, step270737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182932 : Forces 13 101 12 [1,3,0,5,10,9,7,0,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115242 : Forces 13 101 11 [1,3,0,5,10,9,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step182928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182930⟩, step182931⟩, step182932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182933 : Forces 13 101 12 [1,3,0,5,0,9,7,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step182934 : Forces 13 101 12 [1,3,11,5,0,9,7,10,0,0,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step182935 : Forces 13 101 12 [1,3,0,5,11,9,7,10,0,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step270738 : Forces 13 101 13 [1,3,0,5,0,9,7,10,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270739 : Forces 13 101 13 [1,3,12,5,0,9,7,10,11,0,2,6] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step270740 : Forces 13 101 13 [1,3,0,5,12,9,7,10,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step270741 : Forces 13 101 13 [1,3,0,5,0,9,7,10,11,12,2,6] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step182936 : Forces 13 101 12 [1,3,0,5,0,9,7,10,11,0,2,6] [] Required := by
  refine splitGap ?_ step270738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270739⟩, True.intro⟩, step270740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270742 : Forces 13 101 13 [1,3,0,5,0,9,7,10,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step270743 : Forces 13 101 13 [1,3,12,5,0,9,7,10,0,11,2,6] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step270744 : Forces 13 101 13 [1,3,0,5,12,9,7,10,0,11,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step270745 : Forces 13 101 13 [1,3,0,5,0,9,7,10,12,11,2,6] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step182937 : Forces 13 101 12 [1,3,0,5,0,9,7,10,0,11,2,6] [] Required := by
  refine splitGap ?_ step270742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270743⟩, True.intro⟩, step270744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115243 : Forces 13 101 11 [1,3,0,5,0,9,7,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step182933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182934⟩, True.intro⟩, step182935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182936⟩, step182937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182938 : Forces 13 101 12 [1,3,0,5,0,9,7,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182939 : Forces 13 101 12 [1,3,11,5,0,9,7,0,10,0,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step182940 : Forces 13 101 12 [1,3,0,5,11,9,7,0,10,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step270746 : Forces 13 101 13 [1,3,0,5,0,9,7,11,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270747 : Forces 13 101 13 [1,3,12,5,0,9,7,11,10,0,2,6] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step270748 : Forces 13 101 13 [1,3,0,5,12,9,7,11,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step270749 : Forces 13 101 13 [1,3,0,5,0,9,7,11,10,12,2,6] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step182941 : Forces 13 101 12 [1,3,0,5,0,9,7,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step270746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270747⟩, True.intro⟩, step270748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182942 : Forces 13 101 12 [1,3,0,5,0,9,7,0,10,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115244 : Forces 13 101 11 [1,3,0,5,0,9,7,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step182938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182939⟩, True.intro⟩, step182940⟩, True.intro⟩, True.intro⟩, step182941⟩, True.intro⟩, step182942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182943 : Forces 13 101 12 [1,3,0,5,0,9,7,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step182944 : Forces 13 101 12 [1,3,11,5,0,9,7,0,0,10,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step182945 : Forces 13 101 12 [1,3,0,5,11,9,7,0,0,10,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step182946 : Forces 13 101 12 [1,3,0,5,0,9,7,11,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step182947 : Forces 13 101 12 [1,3,0,5,0,9,7,0,11,10,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115245 : Forces 13 101 11 [1,3,0,5,0,9,7,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step182943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182944⟩, True.intro⟩, step182945⟩, True.intro⟩, True.intro⟩, step182946⟩, step182947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62566 : Forces 13 101 10 [1,3,0,5,0,9,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115241⟩, True.intro⟩, step115242⟩, True.intro⟩, True.intro⟩, step115243⟩, step115244⟩, step115245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115246 : Forces 13 101 11 [1,3,0,5,0,0,7,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115247 : Forces 13 101 11 [1,3,10,5,0,0,7,9,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step182948 : Forces 13 101 12 [1,3,0,5,10,0,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step182949 : Forces 13 101 12 [1,3,11,5,10,0,7,9,0,0,2,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step270750 : Forces 13 101 13 [1,3,0,5,10,11,7,9,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step270751 : Forces 13 101 13 [1,3,12,5,10,11,7,9,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270752 : Forces 13 101 13 [1,3,0,5,10,11,7,9,12,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step359205 : Forces 13 101 14 [1,3,0,5,10,11,7,9,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359206 : Forces 13 101 14 [1,3,13,5,10,11,7,9,0,12,2,6] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step359207 : Forces 13 101 14 [1,3,0,5,10,11,7,9,13,12,2,6] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step270753 : Forces 13 101 13 [1,3,0,5,10,11,7,9,0,12,2,6] [] Required := by
  refine splitGap ?_ step359205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182950 : Forces 13 101 12 [1,3,0,5,10,11,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step270750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270752⟩, step270753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182951 : Forces 13 101 12 [1,3,0,5,10,0,7,9,11,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step270754 : Forces 13 101 13 [1,3,0,5,10,0,7,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step270755 : Forces 13 101 13 [1,3,12,5,10,0,7,9,0,11,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270756 : Forces 13 101 13 [1,3,0,5,10,12,7,9,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step270757 : Forces 13 101 13 [1,3,0,5,10,0,7,9,12,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step182952 : Forces 13 101 12 [1,3,0,5,10,0,7,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step270754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270755⟩, True.intro⟩, True.intro⟩, step270756⟩, True.intro⟩, True.intro⟩, step270757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115248 : Forces 13 101 11 [1,3,0,5,10,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step182948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182949⟩, True.intro⟩, True.intro⟩, step182950⟩, True.intro⟩, True.intro⟩, step182951⟩, step182952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182953 : Forces 13 101 12 [1,3,0,5,0,10,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step182954 : Forces 13 101 12 [1,3,11,5,0,10,7,9,0,0,2,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step182955 : Forces 13 101 12 [1,3,0,5,11,10,7,9,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270758 : Forces 13 101 13 [1,3,0,5,0,10,7,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270759 : Forces 13 101 13 [1,3,12,5,0,10,7,9,11,0,2,6] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step270760 : Forces 13 101 13 [1,3,0,5,12,10,7,9,11,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270761 : Forces 13 101 13 [1,3,0,5,0,10,7,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step182956 : Forces 13 101 12 [1,3,0,5,0,10,7,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step270758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270759⟩, True.intro⟩, step270760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270762 : Forces 13 101 13 [1,3,0,5,0,10,7,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step270763 : Forces 13 101 13 [1,3,12,5,0,10,7,9,0,11,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270764 : Forces 13 101 13 [1,3,0,5,12,10,7,9,0,11,2,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step270765 : Forces 13 101 13 [1,3,0,5,0,10,7,9,12,11,2,6] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step182957 : Forces 13 101 12 [1,3,0,5,0,10,7,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step270762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270763⟩, True.intro⟩, step270764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115249 : Forces 13 101 11 [1,3,0,5,0,10,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step182953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182954⟩, True.intro⟩, step182955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182956⟩, step182957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182958 : Forces 13 101 12 [1,3,0,5,0,0,7,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step182959 : Forces 13 101 12 [1,3,11,5,0,0,7,9,10,0,2,6] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step182960 : Forces 13 101 12 [1,3,0,5,11,0,7,9,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270766 : Forces 13 101 13 [1,3,0,5,0,11,7,9,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270767 : Forces 13 101 13 [1,3,12,5,0,11,7,9,10,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270768 : Forces 13 101 13 [1,3,0,5,12,11,7,9,10,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270769 : Forces 13 101 13 [1,3,0,5,0,11,7,9,10,12,2,6] [] Required := by
  refine priced 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(666,p 0x162948)] ?_
  decide +kernel

theorem step182961 : Forces 13 101 12 [1,3,0,5,0,11,7,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step270766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270767⟩, True.intro⟩, step270768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182962 : Forces 13 101 12 [1,3,0,5,0,0,7,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115250 : Forces 13 101 11 [1,3,0,5,0,0,7,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step182958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182959⟩, True.intro⟩, step182960⟩, step182961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182963 : Forces 13 101 12 [1,3,0,5,0,0,7,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step182964 : Forces 13 101 12 [1,3,11,5,0,0,7,9,0,10,2,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step182965 : Forces 13 101 12 [1,3,0,5,11,0,7,9,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step182966 : Forces 13 101 12 [1,3,0,5,0,11,7,9,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step182967 : Forces 13 101 12 [1,3,0,5,0,0,7,9,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step115251 : Forces 13 101 11 [1,3,0,5,0,0,7,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step182963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182964⟩, True.intro⟩, step182965⟩, step182966⟩, True.intro⟩, True.intro⟩, step182967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62567 : Forces 13 101 10 [1,3,0,5,0,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115247⟩, True.intro⟩, step115248⟩, step115249⟩, True.intro⟩, True.intro⟩, step115250⟩, step115251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115252 : Forces 13 101 11 [1,3,0,5,0,0,7,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115253 : Forces 13 101 11 [1,3,10,5,0,0,7,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step182968 : Forces 13 101 12 [1,3,0,5,10,0,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182969 : Forces 13 101 12 [1,3,11,5,10,0,7,0,9,0,2,6] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step270770 : Forces 13 101 13 [1,3,0,5,10,11,7,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270771 : Forces 13 101 13 [1,3,12,5,10,11,7,0,9,0,2,6] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step270772 : Forces 13 101 13 [1,3,0,5,10,11,7,12,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step270773 : Forces 13 101 13 [1,3,0,5,10,11,7,0,9,12,2,6] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step182970 : Forces 13 101 12 [1,3,0,5,10,11,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270772⟩, True.intro⟩, step270773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182971 : Forces 13 101 12 [1,3,0,5,10,0,7,11,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step182972 : Forces 13 101 12 [1,3,0,5,10,0,7,0,9,11,2,6] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step115254 : Forces 13 101 11 [1,3,0,5,10,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step182968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182969⟩, True.intro⟩, True.intro⟩, step182970⟩, True.intro⟩, step182971⟩, True.intro⟩, step182972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182973 : Forces 13 101 12 [1,3,0,5,0,10,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182974 : Forces 13 101 12 [1,3,11,5,0,10,7,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step270774 : Forces 13 101 13 [1,3,0,5,11,10,7,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270775 : Forces 13 101 13 [1,3,12,5,11,10,7,0,9,0,2,6] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step270776 : Forces 13 101 13 [1,3,0,5,11,10,7,12,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step270777 : Forces 13 101 13 [1,3,0,5,11,10,7,0,9,12,2,6] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step182975 : Forces 13 101 12 [1,3,0,5,11,10,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270776⟩, True.intro⟩, step270777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270778 : Forces 13 101 13 [1,3,0,5,0,10,7,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270779 : Forces 13 101 13 [1,3,12,5,0,10,7,11,9,0,2,6] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step270780 : Forces 13 101 13 [1,3,0,5,12,10,7,11,9,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270781 : Forces 13 101 13 [1,3,0,5,0,10,7,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step182976 : Forces 13 101 12 [1,3,0,5,0,10,7,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step270778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270779⟩, True.intro⟩, step270780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182977 : Forces 13 101 12 [1,3,0,5,0,10,7,0,9,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115255 : Forces 13 101 11 [1,3,0,5,0,10,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step182973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182974⟩, True.intro⟩, step182975⟩, True.intro⟩, True.intro⟩, step182976⟩, True.intro⟩, step182977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182978 : Forces 13 101 12 [1,3,0,5,0,0,7,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step182979 : Forces 13 101 12 [1,3,11,5,0,0,7,10,9,0,2,6] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step182980 : Forces 13 101 12 [1,3,0,5,11,0,7,10,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step270782 : Forces 13 101 13 [1,3,0,5,0,11,7,10,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270783 : Forces 13 101 13 [1,3,12,5,0,11,7,10,9,0,2,6] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step270784 : Forces 13 101 13 [1,3,0,5,12,11,7,10,9,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step270785 : Forces 13 101 13 [1,3,0,5,0,11,7,10,9,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step182981 : Forces 13 101 12 [1,3,0,5,0,11,7,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step270782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270783⟩, True.intro⟩, step270784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182982 : Forces 13 101 12 [1,3,0,5,0,0,7,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115256 : Forces 13 101 11 [1,3,0,5,0,0,7,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step182978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182979⟩, True.intro⟩, step182980⟩, step182981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115257 : Forces 13 101 11 [1,3,0,5,0,0,7,0,9,10,2,6] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step62568 : Forces 13 101 10 [1,3,0,5,0,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115253⟩, True.intro⟩, step115254⟩, step115255⟩, True.intro⟩, step115256⟩, True.intro⟩, step115257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115258 : Forces 13 101 11 [1,3,0,5,0,0,7,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115259 : Forces 13 101 11 [1,3,10,5,0,0,7,0,0,9,2,6] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4d11ca40a51852882942),(1,p 0x194c941c89e3148),(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step115260 : Forces 13 101 11 [1,3,0,5,10,0,7,0,0,9,2,6] [] Required := by
  refine priced 9 [(1,p 0xcae4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step115261 : Forces 13 101 11 [1,3,0,5,0,10,7,0,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step115262 : Forces 13 101 11 [1,3,0,5,0,0,7,10,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step115263 : Forces 13 101 11 [1,3,0,5,0,0,7,0,10,9,2,6] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step62569 : Forces 13 101 10 [1,3,0,5,0,0,7,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step115258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115259⟩, True.intro⟩, step115260⟩, step115261⟩, True.intro⟩, step115262⟩, step115263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29406 : Forces 13 101 9 [1,3,0,5,0,0,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62564⟩, True.intro⟩, step62565⟩, step62566⟩, True.intro⟩, step62567⟩, step62568⟩, step62569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13488 : Forces 13 101 8 [1,3,0,5,0,0,7,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29406
  decide +kernel

theorem step62570 : Forces 13 101 10 [1,3,0,5,0,0,0,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62571 : Forces 13 101 10 [1,3,9,5,0,0,0,7,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step62572 : Forces 13 101 10 [1,3,0,5,9,0,0,7,0,0,2,6] [] Required := by
  refine priced 10005 [(152,p 0x32c9894174c8314418834618830c2),(454,p 0x32c9894134c831439882c518828c2),(455,p 0x32c96941344831439882c518828c2),(303,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step115264 : Forces 13 101 11 [1,3,0,5,0,9,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115265 : Forces 13 101 11 [1,3,10,5,0,9,0,7,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step115266 : Forces 13 101 11 [1,3,0,5,10,9,0,7,0,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step182983 : Forces 13 101 12 [1,3,0,5,0,9,10,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step182984 : Forces 13 101 12 [1,3,11,5,0,9,10,7,0,0,2,6] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step270786 : Forces 13 101 13 [1,3,0,5,11,9,10,7,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step270787 : Forces 13 101 13 [1,3,12,5,11,9,10,7,0,0,2,6] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step270788 : Forces 13 101 13 [1,3,0,5,11,9,10,7,12,0,2,6] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step270789 : Forces 13 101 13 [1,3,0,5,11,9,10,7,0,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step182985 : Forces 13 101 12 [1,3,0,5,11,9,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step270786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270788⟩, step270789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270790 : Forces 13 101 13 [1,3,0,5,0,9,10,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270791 : Forces 13 101 13 [1,3,12,5,0,9,10,7,11,0,2,6] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step270792 : Forces 13 101 13 [1,3,0,5,12,9,10,7,11,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step270793 : Forces 13 101 13 [1,3,0,5,0,9,10,7,11,12,2,6] [] Required := by
  refine priced 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(666,p 0x162948)] ?_
  decide +kernel

theorem step182986 : Forces 13 101 12 [1,3,0,5,0,9,10,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step270790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270791⟩, True.intro⟩, step270792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182987 : Forces 13 101 12 [1,3,0,5,0,9,10,7,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115267 : Forces 13 101 11 [1,3,0,5,0,9,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step182983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182984⟩, True.intro⟩, step182985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182986⟩, step182987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182988 : Forces 13 101 12 [1,3,0,5,0,9,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182989 : Forces 13 101 12 [1,3,11,5,0,9,0,7,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step182990 : Forces 13 101 12 [1,3,0,5,11,9,0,7,10,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step270794 : Forces 13 101 13 [1,3,0,5,0,9,11,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270795 : Forces 13 101 13 [1,3,12,5,0,9,11,7,10,0,2,6] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step270796 : Forces 13 101 13 [1,3,0,5,12,9,11,7,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270797 : Forces 13 101 13 [1,3,0,5,0,9,11,7,10,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step182991 : Forces 13 101 12 [1,3,0,5,0,9,11,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step270794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270795⟩, True.intro⟩, step270796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182992 : Forces 13 101 12 [1,3,0,5,0,9,0,7,10,11,2,6] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step115268 : Forces 13 101 11 [1,3,0,5,0,9,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step182988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182989⟩, True.intro⟩, step182990⟩, True.intro⟩, step182991⟩, True.intro⟩, True.intro⟩, step182992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182993 : Forces 13 101 12 [1,3,0,5,0,9,0,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182994 : Forces 13 101 12 [1,3,11,5,0,9,0,7,0,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step359208 : Forces 13 101 14 [1,3,0,5,11,9,0,7,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359209 : Forces 13 101 14 [1,3,13,5,11,9,0,7,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step359210 : Forces 13 101 14 [1,3,0,5,11,9,13,7,0,10,2,6] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step359211 : Forces 13 101 14 [1,3,0,5,11,9,0,7,13,10,2,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step270798 : Forces 13 101 13 [1,3,0,5,11,9,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step359208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359210⟩, True.intro⟩, step359211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182995 : Forces 13 101 12 [1,3,0,5,11,9,0,7,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step270798
  decide +kernel

theorem step182996 : Forces 13 101 12 [1,3,0,5,0,9,11,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step182997 : Forces 13 101 12 [1,3,0,5,0,9,0,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115269 : Forces 13 101 11 [1,3,0,5,0,9,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step182993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182994⟩, True.intro⟩, step182995⟩, True.intro⟩, step182996⟩, True.intro⟩, step182997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62573 : Forces 13 101 10 [1,3,0,5,0,9,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115265⟩, True.intro⟩, step115266⟩, True.intro⟩, step115267⟩, True.intro⟩, step115268⟩, step115269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115270 : Forces 13 101 11 [1,3,0,5,0,0,9,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115271 : Forces 13 101 11 [1,3,10,5,0,0,9,7,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step115272 : Forces 13 101 11 [1,3,0,5,10,0,9,7,0,0,2,6] [] Required := by
  refine priced 10000 [(278,p 0x1964c4a05a4e4c831441882c518828c2),(833,p 0x1964b4a04a4e44831439882c518828c2),(278,p 0xa528318c)] ?_
  decide +kernel

theorem step182998 : Forces 13 101 12 [1,3,0,5,0,10,9,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step182999 : Forces 13 101 12 [1,3,11,5,0,10,9,7,0,0,2,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step183000 : Forces 13 101 12 [1,3,0,5,11,10,9,7,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270799 : Forces 13 101 13 [1,3,0,5,0,10,9,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270800 : Forces 13 101 13 [1,3,12,5,0,10,9,7,11,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270801 : Forces 13 101 13 [1,3,0,5,12,10,9,7,11,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270802 : Forces 13 101 13 [1,3,0,5,0,10,9,7,11,12,2,6] [] Required := by
  refine priced 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(666,p 0x162948)] ?_
  decide +kernel

theorem step183001 : Forces 13 101 12 [1,3,0,5,0,10,9,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step270799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270800⟩, True.intro⟩, step270801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183002 : Forces 13 101 12 [1,3,0,5,0,10,9,7,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115273 : Forces 13 101 11 [1,3,0,5,0,10,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step182998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182999⟩, True.intro⟩, step183000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183001⟩, step183002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183003 : Forces 13 101 12 [1,3,0,5,0,0,9,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step183004 : Forces 13 101 12 [1,3,11,5,0,0,9,7,10,0,2,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step183005 : Forces 13 101 12 [1,3,0,5,11,0,9,7,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270803 : Forces 13 101 13 [1,3,0,5,0,11,9,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270804 : Forces 13 101 13 [1,3,12,5,0,11,9,7,10,0,2,6] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step270805 : Forces 13 101 13 [1,3,0,5,12,11,9,7,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270806 : Forces 13 101 13 [1,3,0,5,0,11,9,7,10,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183006 : Forces 13 101 12 [1,3,0,5,0,11,9,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step270803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270804⟩, True.intro⟩, step270805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183007 : Forces 13 101 12 [1,3,0,5,0,0,9,7,10,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step115274 : Forces 13 101 11 [1,3,0,5,0,0,9,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183004⟩, True.intro⟩, step183005⟩, step183006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183008 : Forces 13 101 12 [1,3,0,5,0,0,9,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step183009 : Forces 13 101 12 [1,3,11,5,0,0,9,7,0,10,2,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step183010 : Forces 13 101 12 [1,3,0,5,11,0,9,7,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step359212 : Forces 13 101 14 [1,3,0,5,0,11,9,7,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359213 : Forces 13 101 14 [1,3,13,5,0,11,9,7,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step359214 : Forces 13 101 14 [1,3,0,5,13,11,9,7,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step359215 : Forces 13 101 14 [1,3,0,5,0,11,9,7,13,10,2,6] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step270807 : Forces 13 101 13 [1,3,0,5,0,11,9,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step359212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359213⟩, True.intro⟩, step359214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183011 : Forces 13 101 12 [1,3,0,5,0,11,9,7,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step270807
  decide +kernel

theorem step183012 : Forces 13 101 12 [1,3,0,5,0,0,9,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115275 : Forces 13 101 11 [1,3,0,5,0,0,9,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step183008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183009⟩, True.intro⟩, step183010⟩, step183011⟩, True.intro⟩, True.intro⟩, step183012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62574 : Forces 13 101 10 [1,3,0,5,0,0,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115271⟩, True.intro⟩, step115272⟩, step115273⟩, True.intro⟩, True.intro⟩, step115274⟩, step115275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62575 : Forces 13 101 10 [1,3,0,5,0,0,0,7,9,0,2,6] [] Required := by
  refine priced 10002 [(698,p 0x3262923148269a239482c518828c2),(232,p 0x3262922d482699e31482c518828c2),(233,p 0x3262922d482689a31482c418820c2),(930,p 0x1e318c)] ?_
  decide +kernel

theorem step115276 : Forces 13 101 11 [1,3,0,5,0,0,0,7,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step115277 : Forces 13 101 11 [1,3,10,5,0,0,0,7,0,9,2,6] [] Required := by
  refine priced 18 [(1,p 0xc9894134d11ca40a51852882942),(1,p 0x1925282689e3148),(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step115278 : Forces 13 101 11 [1,3,0,5,10,0,0,7,0,9,2,6] [] Required := by
  refine priced 10000 [(556,p 0xc9894134c831439882c518828c2),(555,p 0xc96941344831439882c518828c2),(556,p 0x1e318c)] ?_
  decide +kernel

theorem step115279 : Forces 13 101 11 [1,3,0,5,0,10,0,7,0,9,2,6] [] Required := by
  refine priced 20 [(2,p 0xc96941320e61e31482c418820c2),(1,p 0xb92941120e61a314824418820c2),(4,p 0x739c294a)] ?_
  decide +kernel

theorem step115280 : Forces 13 101 11 [1,3,0,5,0,0,10,7,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step115281 : Forces 13 101 11 [1,3,0,5,0,0,0,7,10,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62576 : Forces 13 101 10 [1,3,0,5,0,0,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step115276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115277⟩, True.intro⟩, step115278⟩, step115279⟩, step115280⟩, True.intro⟩, step115281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29407 : Forces 13 101 9 [1,3,0,5,0,0,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step62570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62571⟩, True.intro⟩, step62572⟩, step62573⟩, step62574⟩, True.intro⟩, step62575⟩, step62576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13489 : Forces 13 101 8 [1,3,0,5,0,0,0,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29407
  decide +kernel

theorem step13490 : Forces 13 101 8 [1,3,0,5,0,0,0,0,7,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step13491 : Forces 13 101 8 [1,3,0,5,0,0,0,0,0,7,2,6] [] Required := by
  refine priced 10002 [(833,p 0x32aa279e314824418820c2),(834,p 0x32aa279a294824418820c2),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step6372 : Forces 13 101 7 [1,3,0,0,5,0,0,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f2c518828c2),(1,p 0x64c62ccb29a688e628d24418820c2),(1,p 0x64c62cca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
