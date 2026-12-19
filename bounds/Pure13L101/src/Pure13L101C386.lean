import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5591 : Forces 13 101 7 [1,0,0,4,0,0,2,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step59125 : Forces 13 101 10 [1,6,0,4,0,0,2,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step59126 : Forces 13 101 10 [1,6,9,4,0,0,2,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step111528 : Forces 13 101 11 [1,6,0,4,9,0,2,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111529 : Forces 13 101 11 [1,6,10,4,9,0,2,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step111530 : Forces 13 101 11 [1,6,0,4,9,10,2,0,0,0,5,3] [] Required := by
  refine priced 10004 [(154,p 0x1965931071483094144a083c718838c2),(308,p 0xcb29928388418420a2c418820c2),(615,p 0x6594c941c420c24418820c2),(308,p 0x6574c941c420c24418820c2),(461,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step179024 : Forces 13 101 12 [1,6,0,4,9,0,2,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179025 : Forces 13 101 12 [1,6,11,4,9,0,2,10,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step179026 : Forces 13 101 12 [1,6,0,4,9,11,2,10,0,0,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step179027 : Forces 13 101 12 [1,6,0,4,9,0,2,10,11,0,5,3] [] Required := by
  refine priced 99 [(2,p 0xc98a48c520628e4c831441882c518828c2),(3,p 0xc98a48b520528e4c831441882c518828c2),(1,p 0xc98a48a520528e4c831441882c518828c2),(2,p 0xc98a48a520528e4c831439882c518828c2),(3,p 0xc98a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step407722 : Forces 13 101 15 [1,6,0,4,9,0,2,10,0,11,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407723 : Forces 13 101 15 [1,6,14,4,9,0,2,10,0,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step407724 : Forces 13 101 15 [1,6,0,4,9,14,2,10,0,11,5,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407725 : Forces 13 101 15 [1,6,0,4,9,0,2,10,14,11,5,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step356655 : Forces 13 101 14 [1,6,0,4,9,0,2,10,0,11,5,3] [] Required := by
  refine splitGap ?_ step407722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407723⟩, True.intro⟩, True.intro⟩, step407724⟩, True.intro⟩, True.intro⟩, step407725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266956 : Forces 13 101 13 [1,6,0,4,9,0,2,10,0,11,5,3] [] Required := by
  refine advance 3 5 ?_ step356655
  decide +kernel

theorem step179028 : Forces 13 101 12 [1,6,0,4,9,0,2,10,0,11,5,3] [] Required := by
  refine advance 6 8 ?_ step266956
  decide +kernel

theorem step111531 : Forces 13 101 11 [1,6,0,4,9,0,2,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step179024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179025⟩, True.intro⟩, True.intro⟩, step179026⟩, True.intro⟩, True.intro⟩, step179027⟩, step179028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179029 : Forces 13 101 12 [1,6,0,4,9,0,2,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179030 : Forces 13 101 12 [1,6,11,4,9,0,2,0,10,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step179031 : Forces 13 101 12 [1,6,0,4,9,11,2,0,10,0,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step179032 : Forces 13 101 12 [1,6,0,4,9,0,2,11,10,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step266957 : Forces 13 101 13 [1,6,0,4,9,0,2,0,10,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266958 : Forces 13 101 13 [1,6,12,4,9,0,2,0,10,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step266959 : Forces 13 101 13 [1,6,0,4,9,12,2,0,10,11,5,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step266960 : Forces 13 101 13 [1,6,0,4,9,0,2,12,10,11,5,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step179033 : Forces 13 101 12 [1,6,0,4,9,0,2,0,10,11,5,3] [] Required := by
  refine splitGap ?_ step266957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266958⟩, True.intro⟩, True.intro⟩, step266959⟩, True.intro⟩, step266960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111532 : Forces 13 101 11 [1,6,0,4,9,0,2,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step179029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179030⟩, True.intro⟩, True.intro⟩, step179031⟩, True.intro⟩, step179032⟩, True.intro⟩, step179033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179034 : Forces 13 101 12 [1,6,0,4,9,0,2,0,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179035 : Forces 13 101 12 [1,6,11,4,9,0,2,0,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step179036 : Forces 13 101 12 [1,6,0,4,9,11,2,0,0,10,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step179037 : Forces 13 101 12 [1,6,0,4,9,0,2,11,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step266961 : Forces 13 101 13 [1,6,0,4,9,0,2,0,11,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266962 : Forces 13 101 13 [1,6,12,4,9,0,2,0,11,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step266963 : Forces 13 101 13 [1,6,0,4,9,12,2,0,11,10,5,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step266964 : Forces 13 101 13 [1,6,0,4,9,0,2,12,11,10,5,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step179038 : Forces 13 101 12 [1,6,0,4,9,0,2,0,11,10,5,3] [] Required := by
  refine splitGap ?_ step266961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266962⟩, True.intro⟩, True.intro⟩, step266963⟩, True.intro⟩, step266964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111533 : Forces 13 101 11 [1,6,0,4,9,0,2,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step179034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179035⟩, True.intro⟩, True.intro⟩, step179036⟩, True.intro⟩, step179037⟩, step179038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59127 : Forces 13 101 10 [1,6,0,4,9,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step111528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111529⟩, True.intro⟩, True.intro⟩, step111530⟩, True.intro⟩, step111531⟩, step111532⟩, step111533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111534 : Forces 13 101 11 [1,6,0,4,0,9,2,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step111535 : Forces 13 101 11 [1,6,10,4,0,9,2,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step111536 : Forces 13 101 11 [1,6,0,4,10,9,2,0,0,0,5,3] [] Required := by
  refine priced 10004 [(154,p 0x1965931071483094144a083c718838c2),(308,p 0xcb29928388418420a2c418820c2),(615,p 0x6594c941c420c24418820c2),(308,p 0x6574c941c420c24418820c2),(461,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step356656 : Forces 13 101 14 [1,6,0,4,0,9,2,10,0,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step356657 : Forces 13 101 14 [1,6,13,4,0,9,2,10,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0xcaa4a5025271e2948)] ?_
  decide +kernel

theorem step356658 : Forces 13 101 14 [1,6,0,4,13,9,2,10,0,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e24418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step407726 : Forces 13 101 15 [1,6,0,4,0,9,2,10,13,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407727 : Forces 13 101 15 [1,6,14,4,0,9,2,10,13,0,5,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step407728 : Forces 13 101 15 [1,6,0,4,14,9,2,10,13,0,5,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step433694 : Forces 13 101 16 [1,6,0,4,0,9,2,10,13,14,5,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433695 : Forces 13 101 16 [1,6,15,4,0,9,2,10,13,14,5,3] [] Required := by
  refine collision 0 3 9 12 22 ?_
  decide +kernel

theorem step433696 : Forces 13 101 16 [1,6,0,4,15,9,2,10,13,14,5,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step407729 : Forces 13 101 15 [1,6,0,4,0,9,2,10,13,14,5,3] [] Required := by
  refine splitGap ?_ step433694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433695⟩, True.intro⟩, step433696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356659 : Forces 13 101 14 [1,6,0,4,0,9,2,10,13,0,5,3] [] Required := by
  refine splitGap ?_ step407726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407727⟩, True.intro⟩, step407728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356660 : Forces 13 101 14 [1,6,0,4,0,9,2,10,0,13,5,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step266965 : Forces 13 101 13 [1,6,0,4,0,9,2,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step356656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356657⟩, True.intro⟩, step356658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356659⟩, step356660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179039 : Forces 13 101 12 [1,6,0,4,0,9,2,10,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step266965
  decide +kernel

theorem step111537 : Forces 13 101 11 [1,6,0,4,0,9,2,10,0,0,5,3] [] Required := by
  refine advance 5 7 ?_ step179039
  decide +kernel

theorem step111538 : Forces 13 101 11 [1,6,0,4,0,9,2,0,10,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step266966 : Forces 13 101 13 [1,6,0,4,0,9,2,0,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step266967 : Forces 13 101 13 [1,6,12,4,0,9,2,0,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step266968 : Forces 13 101 13 [1,6,0,4,12,9,2,0,0,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x194c941c420c24418820c2)] ?_
  decide +kernel

theorem step356661 : Forces 13 101 14 [1,6,0,4,0,9,2,12,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step356662 : Forces 13 101 14 [1,6,13,4,0,9,2,12,0,10,5,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step445021 : Forces 13 101 17 [1,6,0,4,13,9,2,12,0,10,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445022 : Forces 13 101 17 [1,6,16,4,13,9,2,12,0,10,5,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step445023 : Forces 13 101 17 [1,6,0,4,13,9,2,12,16,10,5,3] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step433697 : Forces 13 101 16 [1,6,0,4,13,9,2,12,0,10,5,3] [] Required := by
  refine splitGap ?_ step445021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407730 : Forces 13 101 15 [1,6,0,4,13,9,2,12,0,10,5,3] [] Required := by
  refine advance 9 11 ?_ step433697
  decide +kernel

theorem step356663 : Forces 13 101 14 [1,6,0,4,13,9,2,12,0,10,5,3] [] Required := by
  refine advance 6 8 ?_ step407730
  decide +kernel

theorem step356664 : Forces 13 101 14 [1,6,0,4,0,9,2,12,13,10,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266969 : Forces 13 101 13 [1,6,0,4,0,9,2,12,0,10,5,3] [] Required := by
  refine splitGap ?_ step356661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356662⟩, True.intro⟩, step356663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266970 : Forces 13 101 13 [1,6,0,4,0,9,2,0,12,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step179040 : Forces 13 101 12 [1,6,0,4,0,9,2,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step266966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266967⟩, True.intro⟩, step266968⟩, True.intro⟩, True.intro⟩, step266969⟩, step266970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111539 : Forces 13 101 11 [1,6,0,4,0,9,2,0,0,10,5,3] [] Required := by
  refine advance 5 7 ?_ step179040
  decide +kernel

theorem step59128 : Forces 13 101 10 [1,6,0,4,0,9,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step111534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111535⟩, True.intro⟩, step111536⟩, True.intro⟩, True.intro⟩, step111537⟩, step111538⟩, step111539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111540 : Forces 13 101 11 [1,6,0,4,0,0,2,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step111541 : Forces 13 101 11 [1,6,10,4,0,0,2,9,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step266971 : Forces 13 101 13 [1,6,0,4,10,0,2,9,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266972 : Forces 13 101 13 [1,6,12,4,10,0,2,9,0,0,5,3] [] Required := by
  refine priced 5000 [(156,p 0x1964c4a05a4e4483143988),(469,p 0x1964a4a04a4e4483143988)] ?_
  decide +kernel

theorem step266973 : Forces 13 101 13 [1,6,0,4,10,12,2,9,0,0,5,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step266974 : Forces 13 101 13 [1,6,0,4,10,0,2,9,12,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c8314418834518828c2),(527,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step356665 : Forces 13 101 14 [1,6,0,4,10,0,2,9,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356666 : Forces 13 101 14 [1,6,13,4,10,0,2,9,0,12,5,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step356667 : Forces 13 101 14 [1,6,0,4,10,13,2,9,0,12,5,3] [] Required := by
  refine priced 9 [(1,p 0xc94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step356668 : Forces 13 101 14 [1,6,0,4,10,0,2,9,13,12,5,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step266975 : Forces 13 101 13 [1,6,0,4,10,0,2,9,0,12,5,3] [] Required := by
  refine splitGap ?_ step356665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356666⟩, True.intro⟩, True.intro⟩, step356667⟩, True.intro⟩, True.intro⟩, step356668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179041 : Forces 13 101 12 [1,6,0,4,10,0,2,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step266971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266972⟩, True.intro⟩, True.intro⟩, step266973⟩, True.intro⟩, True.intro⟩, step266974⟩, step266975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111542 : Forces 13 101 11 [1,6,0,4,10,0,2,9,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step179041
  decide +kernel

theorem step356669 : Forces 13 101 14 [1,6,0,4,0,10,2,9,0,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step356670 : Forces 13 101 14 [1,6,13,4,0,10,2,9,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step356671 : Forces 13 101 14 [1,6,0,4,13,10,2,9,0,0,5,3] [] Required := by
  refine priced 5000 [(242,p 0xcb2625031271893094944a4844718838c2),(161,p 0x195494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step407731 : Forces 13 101 15 [1,6,0,4,0,10,2,9,13,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407732 : Forces 13 101 15 [1,6,14,4,0,10,2,9,13,0,5,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step407733 : Forces 13 101 15 [1,6,0,4,14,10,2,9,13,0,5,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step407734 : Forces 13 101 15 [1,6,0,4,0,10,2,9,13,14,5,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step356672 : Forces 13 101 14 [1,6,0,4,0,10,2,9,13,0,5,3] [] Required := by
  refine splitGap ?_ step407731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407732⟩, True.intro⟩, step407733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356673 : Forces 13 101 14 [1,6,0,4,0,10,2,9,0,13,5,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step266976 : Forces 13 101 13 [1,6,0,4,0,10,2,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step356669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356670⟩, True.intro⟩, step356671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356672⟩, step356673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179042 : Forces 13 101 12 [1,6,0,4,0,10,2,9,0,0,5,3] [] Required := by
  refine advance 5 7 ?_ step266976
  decide +kernel

theorem step111543 : Forces 13 101 11 [1,6,0,4,0,10,2,9,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step179042
  decide +kernel

theorem step266977 : Forces 13 101 13 [1,6,0,4,0,0,2,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step266978 : Forces 13 101 13 [1,6,12,4,0,0,2,9,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step266979 : Forces 13 101 13 [1,6,0,4,12,0,2,9,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step356674 : Forces 13 101 14 [1,6,0,4,0,12,2,9,10,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356675 : Forces 13 101 14 [1,6,13,4,0,12,2,9,10,0,5,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step356676 : Forces 13 101 14 [1,6,0,4,13,12,2,9,10,0,5,3] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step356677 : Forces 13 101 14 [1,6,0,4,0,12,2,9,10,13,5,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step266980 : Forces 13 101 13 [1,6,0,4,0,12,2,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step356674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356675⟩, True.intro⟩, step356676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266981 : Forces 13 101 13 [1,6,0,4,0,0,2,9,10,12,5,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step179043 : Forces 13 101 12 [1,6,0,4,0,0,2,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step266977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266978⟩, True.intro⟩, step266979⟩, step266980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111544 : Forces 13 101 11 [1,6,0,4,0,0,2,9,10,0,5,3] [] Required := by
  refine advance 6 8 ?_ step179043
  decide +kernel

theorem step266982 : Forces 13 101 13 [1,6,0,4,0,0,2,9,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266983 : Forces 13 101 13 [1,6,12,4,0,0,2,9,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356678 : Forces 13 101 14 [1,6,0,4,12,0,2,9,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356679 : Forces 13 101 14 [1,6,13,4,12,0,2,9,0,10,5,3] [] Required := by
  refine priced 10001 [(1667,p 0xa92940949c398c),(3333,p 0x94a4398c)] ?_
  decide +kernel

theorem step356680 : Forces 13 101 14 [1,6,0,4,12,13,2,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356681 : Forces 13 101 14 [1,6,0,4,12,0,2,9,13,10,5,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step266984 : Forces 13 101 13 [1,6,0,4,12,0,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step356678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356679⟩, True.intro⟩, True.intro⟩, step356680⟩, True.intro⟩, True.intro⟩, step356681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356682 : Forces 13 101 14 [1,6,0,4,0,12,2,9,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step356683 : Forces 13 101 14 [1,6,13,4,0,12,2,9,0,10,5,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step445024 : Forces 13 101 17 [1,6,0,4,13,12,2,9,0,10,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445025 : Forces 13 101 17 [1,6,16,4,13,12,2,9,0,10,5,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step445026 : Forces 13 101 17 [1,6,0,4,13,12,2,9,16,10,5,3] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step433698 : Forces 13 101 16 [1,6,0,4,13,12,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step445024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407735 : Forces 13 101 15 [1,6,0,4,13,12,2,9,0,10,5,3] [] Required := by
  refine advance 9 11 ?_ step433698
  decide +kernel

theorem step356684 : Forces 13 101 14 [1,6,0,4,13,12,2,9,0,10,5,3] [] Required := by
  refine advance 5 7 ?_ step407735
  decide +kernel

theorem step356685 : Forces 13 101 14 [1,6,0,4,0,12,2,9,13,10,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266985 : Forces 13 101 13 [1,6,0,4,0,12,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step356682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356683⟩, True.intro⟩, step356684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266986 : Forces 13 101 13 [1,6,0,4,0,0,2,9,12,10,5,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step179044 : Forces 13 101 12 [1,6,0,4,0,0,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step266982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266983⟩, True.intro⟩, step266984⟩, step266985⟩, True.intro⟩, True.intro⟩, step266986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111545 : Forces 13 101 11 [1,6,0,4,0,0,2,9,0,10,5,3] [] Required := by
  refine advance 6 8 ?_ step179044
  decide +kernel

theorem step59129 : Forces 13 101 10 [1,6,0,4,0,0,2,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step111540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111541⟩, True.intro⟩, step111542⟩, step111543⟩, True.intro⟩, True.intro⟩, step111544⟩, step111545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111546 : Forces 13 101 11 [1,6,0,4,0,0,2,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111547 : Forces 13 101 11 [1,6,10,4,0,0,2,0,9,0,5,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step179045 : Forces 13 101 12 [1,6,0,4,10,0,2,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179046 : Forces 13 101 12 [1,6,11,4,10,0,2,0,9,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179047 : Forces 13 101 12 [1,6,0,4,10,11,2,0,9,0,5,3] [] Required := by
  refine priced 9996 [(370,p 0xc98a49931071483094144a083c718838c2),(741,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step179048 : Forces 13 101 12 [1,6,0,4,10,0,2,11,9,0,5,3] [] Required := by
  refine priced 99 [(2,p 0xc98a48c520628e4c831441882c518828c2),(3,p 0xc98a48b520528e4c831441882c518828c2),(1,p 0xc98a48a520528e4c831441882c518828c2),(2,p 0xc98a48a520528e4c831439882c518828c2),(3,p 0xc98a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step266987 : Forces 13 101 13 [1,6,0,4,10,0,2,0,9,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266988 : Forces 13 101 13 [1,6,12,4,10,0,2,0,9,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step266989 : Forces 13 101 13 [1,6,0,4,10,12,2,0,9,11,5,3] [] Required := by
  refine collision 3 7 8 12 28 ?_
  decide +kernel

theorem step266990 : Forces 13 101 13 [1,6,0,4,10,0,2,12,9,11,5,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step179049 : Forces 13 101 12 [1,6,0,4,10,0,2,0,9,11,5,3] [] Required := by
  refine splitGap ?_ step266987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266988⟩, True.intro⟩, True.intro⟩, step266989⟩, True.intro⟩, step266990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111548 : Forces 13 101 11 [1,6,0,4,10,0,2,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step179045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179046⟩, True.intro⟩, True.intro⟩, step179047⟩, True.intro⟩, step179048⟩, True.intro⟩, step179049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111549 : Forces 13 101 11 [1,6,0,4,0,10,2,0,9,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step179050 : Forces 13 101 12 [1,6,0,4,0,0,2,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step179051 : Forces 13 101 12 [1,6,11,4,0,0,2,10,9,0,5,3] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step179052 : Forces 13 101 12 [1,6,0,4,11,0,2,10,9,0,5,3] [] Required := by
  refine priced 99 [(2,p 0xc98a48c520628e4c831441882c518828c2),(3,p 0xc98a48b520528e4c831441882c518828c2),(1,p 0xc98a48a520528e4c831441882c518828c2),(2,p 0xc98a48a520528e4c831439882c518828c2),(3,p 0xc98a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step407736 : Forces 13 101 15 [1,6,0,4,0,11,2,10,9,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407737 : Forces 13 101 15 [1,6,14,4,0,11,2,10,9,0,5,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step407738 : Forces 13 101 15 [1,6,0,4,14,11,2,10,9,0,5,3] [] Required := by
  refine priced 10003 [(370,p 0x19314918a40c51c5a8c44718838c2),(371,p 0x19314918a40c51c528c3c518828c2)] ?_
  decide +kernel

theorem step407739 : Forces 13 101 15 [1,6,0,4,0,11,2,10,9,14,5,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step356686 : Forces 13 101 14 [1,6,0,4,0,11,2,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step407736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407737⟩, True.intro⟩, step407738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266991 : Forces 13 101 13 [1,6,0,4,0,11,2,10,9,0,5,3] [] Required := by
  refine advance 5 7 ?_ step356686
  decide +kernel

theorem step179053 : Forces 13 101 12 [1,6,0,4,0,11,2,10,9,0,5,3] [] Required := by
  refine advance 6 8 ?_ step266991
  decide +kernel

theorem step179054 : Forces 13 101 12 [1,6,0,4,0,0,2,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111550 : Forces 13 101 11 [1,6,0,4,0,0,2,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step179050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179051⟩, True.intro⟩, step179052⟩, step179053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111551 : Forces 13 101 11 [1,6,0,4,0,0,2,0,9,10,5,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step59130 : Forces 13 101 10 [1,6,0,4,0,0,2,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step111546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111547⟩, True.intro⟩, step111548⟩, step111549⟩, True.intro⟩, step111550⟩, True.intro⟩, step111551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111552 : Forces 13 101 11 [1,6,0,4,0,0,2,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111553 : Forces 13 101 11 [1,6,10,4,0,0,2,0,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step111554 : Forces 13 101 11 [1,6,0,4,10,0,2,0,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step179055 : Forces 13 101 12 [1,6,0,4,0,10,2,0,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step179056 : Forces 13 101 12 [1,6,11,4,0,10,2,0,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step179057 : Forces 13 101 12 [1,6,0,4,11,10,2,0,0,9,5,3] [] Required := by
  refine priced 25 [(1,p 0x329928388418420a2c418820c2),(2,p 0x194c941c420c24418820c2),(1,p 0x174c941c420c24418820c2),(2,p 0x9a2420e)] ?_
  decide +kernel

theorem step433699 : Forces 13 101 16 [1,6,0,4,0,10,2,11,0,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445027 : Forces 13 101 17 [1,6,15,4,0,10,2,11,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step445028 : Forces 13 101 17 [1,6,15,4,16,10,2,11,0,9,5,3] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step445029 : Forces 13 101 17 [1,6,15,4,0,10,2,11,16,9,5,3] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step433700 : Forces 13 101 16 [1,6,15,4,0,10,2,11,0,9,5,3] [] Required := by
  refine splitGap ?_ step445027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445030 : Forces 13 101 17 [1,6,0,4,15,10,2,11,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445031 : Forces 13 101 17 [1,6,16,4,15,10,2,11,0,9,5,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step445032 : Forces 13 101 17 [1,6,0,4,15,10,2,11,16,9,5,3] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step433701 : Forces 13 101 16 [1,6,0,4,15,10,2,11,0,9,5,3] [] Required := by
  refine splitGap ?_ step445030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445033 : Forces 13 101 17 [1,6,0,4,0,10,2,11,15,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445034 : Forces 13 101 17 [1,6,16,4,0,10,2,11,15,9,5,3] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step445035 : Forces 13 101 17 [1,6,0,4,16,10,2,11,15,9,5,3] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step433702 : Forces 13 101 16 [1,6,0,4,0,10,2,11,15,9,5,3] [] Required := by
  refine splitGap ?_ step445033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445034⟩, True.intro⟩, step445035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407740 : Forces 13 101 15 [1,6,0,4,0,10,2,11,0,9,5,3] [] Required := by
  refine splitGap ?_ step433699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433700⟩, True.intro⟩, step433701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356687 : Forces 13 101 14 [1,6,0,4,0,10,2,11,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step407740
  decide +kernel

theorem step266992 : Forces 13 101 13 [1,6,0,4,0,10,2,11,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step356687
  decide +kernel

theorem step179058 : Forces 13 101 12 [1,6,0,4,0,10,2,11,0,9,5,3] [] Required := by
  refine advance 5 7 ?_ step266992
  decide +kernel

theorem step179059 : Forces 13 101 12 [1,6,0,4,0,10,2,0,11,9,5,3] [] Required := by
  refine priced 10003 [(417,p 0x2e520e25061e394824418820c2),(1250,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step111555 : Forces 13 101 11 [1,6,0,4,0,10,2,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step179055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179056⟩, True.intro⟩, step179057⟩, True.intro⟩, True.intro⟩, step179058⟩, step179059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179060 : Forces 13 101 12 [1,6,0,4,0,0,2,10,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step179061 : Forces 13 101 12 [1,6,11,4,0,0,2,10,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356688 : Forces 13 101 14 [1,6,0,4,11,0,2,10,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356689 : Forces 13 101 14 [1,6,13,4,11,0,2,10,0,9,5,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step356690 : Forces 13 101 14 [1,6,0,4,11,13,2,10,0,9,5,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step356691 : Forces 13 101 14 [1,6,0,4,11,0,2,10,13,9,5,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step266993 : Forces 13 101 13 [1,6,0,4,11,0,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step356688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356689⟩, True.intro⟩, True.intro⟩, step356690⟩, True.intro⟩, True.intro⟩, step356691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179062 : Forces 13 101 12 [1,6,0,4,11,0,2,10,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step266993
  decide +kernel

theorem step433703 : Forces 13 101 16 [1,6,0,4,0,11,2,10,0,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445036 : Forces 13 101 17 [1,6,15,4,0,11,2,10,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450526 : Forces 13 101 19 [1,6,15,4,16,11,2,10,0,9,5,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450527 : Forces 13 101 19 [1,6,15,4,16,11,2,10,18,9,5,3] [] Required := by
  refine collision 2 5 8 12 35 ?_
  decide +kernel

theorem step449375 : Forces 13 101 18 [1,6,15,4,16,11,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step450526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445037 : Forces 13 101 17 [1,6,15,4,16,11,2,10,0,9,5,3] [] Required := by
  refine advance 9 12 ?_ step449375
  decide +kernel

theorem step445038 : Forces 13 101 17 [1,6,15,4,0,11,2,10,16,9,5,3] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step433704 : Forces 13 101 16 [1,6,15,4,0,11,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step445036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445039 : Forces 13 101 17 [1,6,0,4,15,11,2,10,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445040 : Forces 13 101 17 [1,6,16,4,15,11,2,10,0,9,5,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step445041 : Forces 13 101 17 [1,6,0,4,15,11,2,10,16,9,5,3] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step433705 : Forces 13 101 16 [1,6,0,4,15,11,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step445039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445042 : Forces 13 101 17 [1,6,0,4,0,11,2,10,15,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445043 : Forces 13 101 17 [1,6,16,4,0,11,2,10,15,9,5,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step445044 : Forces 13 101 17 [1,6,0,4,16,11,2,10,15,9,5,3] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step433706 : Forces 13 101 16 [1,6,0,4,0,11,2,10,15,9,5,3] [] Required := by
  refine splitGap ?_ step445042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445043⟩, True.intro⟩, step445044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407741 : Forces 13 101 15 [1,6,0,4,0,11,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step433703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433704⟩, True.intro⟩, step433705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356692 : Forces 13 101 14 [1,6,0,4,0,11,2,10,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step407741
  decide +kernel

theorem step266994 : Forces 13 101 13 [1,6,0,4,0,11,2,10,0,9,5,3] [] Required := by
  refine advance 5 7 ?_ step356692
  decide +kernel

theorem step179063 : Forces 13 101 12 [1,6,0,4,0,11,2,10,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step266994
  decide +kernel

theorem step179064 : Forces 13 101 12 [1,6,0,4,0,0,2,10,11,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111556 : Forces 13 101 11 [1,6,0,4,0,0,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step179060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179061⟩, True.intro⟩, step179062⟩, step179063⟩, True.intro⟩, True.intro⟩, step179064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111557 : Forces 13 101 11 [1,6,0,4,0,0,2,0,10,9,5,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step59131 : Forces 13 101 10 [1,6,0,4,0,0,2,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step111552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111553⟩, True.intro⟩, step111554⟩, step111555⟩, True.intro⟩, step111556⟩, step111557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27388 : Forces 13 101 9 [1,6,0,4,0,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step59125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59126⟩, True.intro⟩, step59127⟩, step59128⟩, True.intro⟩, step59129⟩, step59130⟩, step59131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12507 : Forces 13 101 8 [1,6,0,4,0,0,2,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27388
  decide +kernel

theorem step5592 : Forces 13 101 7 [1,6,0,4,0,0,2,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12507
  decide +kernel

theorem step5593 : Forces 13 101 7 [1,0,6,4,0,0,2,0,0,0,5,3] [] Required := by
  refine priced 10005 [(280,p 0x65964c41c9a2394814a3162882),(217,p 0x6594c941c89e314814a3122082),(776,p 0x6574c941c89e314814a3122082),(187,p 0x32ba64a0e44f18a4122082),(31,p 0x32aa64a0e44b14a4122082),(124,p 0x329a2420e3cb14a40e1882),(31,p 0x529444841c398c)] ?_
  decide +kernel

theorem step5594 : Forces 13 101 7 [1,0,0,4,6,0,2,0,0,0,5,3] [] Required := by
  refine priced 10004 [(426,p 0x65964c41c99062883107962882),(425,p 0x65954941c89062873105962882),(213,p 0x6594c941c88e62873105922082),(319,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step5595 : Forces 13 101 7 [1,0,0,4,0,6,2,0,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5596 : Forces 13 101 7 [1,0,0,4,0,0,2,6,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5597 : Forces 13 101 7 [1,0,0,4,0,0,2,0,6,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x64c524a9483933c72905962882),(1,p 0x64c524a9483933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5598 : Forces 13 101 7 [1,0,0,4,0,0,2,0,0,6,5,3] [] Required := by
  refine priced 10000 [(1111,p 0x32a9483913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step2125 : Forces 13 101 6 [1,0,0,4,0,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step5591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5592⟩, step5593⟩, True.intro⟩, step5594⟩, step5595⟩, True.intro⟩, step5596⟩, step5597⟩, step5598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2126 : Forces 13 101 6 [1,0,0,0,4,0,2,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step12508 : Forces 13 101 8 [1,5,0,0,4,0,2,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
