import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13877 : Forces 13 101 8 [1,0,0,5,0,0,0,3,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step63888 : Forces 13 101 10 [1,7,0,5,0,0,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step63889 : Forces 13 101 10 [1,7,9,5,0,0,0,3,0,0,2,4] [] Required := by
  refine priced 10002 [(667,p 0x32c9894134cf18a40c51852882942),(666,p 0x65325282689a2948),(667,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step63890 : Forces 13 101 10 [1,7,0,5,9,0,0,3,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32c989417448314418834518828c2),(1,p 0x32c989413448314418834518828c2)] ?_
  decide +kernel

theorem step117898 : Forces 13 101 11 [1,7,0,5,0,9,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117899 : Forces 13 101 11 [1,7,10,5,0,9,0,3,0,0,2,4] [] Required := by
  refine priced 10001 [(392,p 0x1964c4a099273111ca40c51852882942),(784,p 0x65729282641cc3462902946),(197,p 0x32992941320e61a2948),(392,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step117900 : Forces 13 101 11 [1,7,0,5,10,9,0,3,0,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step187954 : Forces 13 101 12 [1,7,0,5,0,9,10,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187955 : Forces 13 101 12 [1,7,11,5,0,9,10,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step187956 : Forces 13 101 12 [1,7,0,5,11,9,10,3,0,0,2,4] [] Required := by
  refine priced 10004 [(870,p 0x32c98940a49c4a4c34518828c2),(217,p 0xca64a5024418820c2),(652,p 0x5294)] ?_
  decide +kernel

theorem step275841 : Forces 13 101 13 [1,7,0,5,0,9,10,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275842 : Forces 13 101 13 [1,7,12,5,0,9,10,3,11,0,2,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step275843 : Forces 13 101 13 [1,7,0,5,12,9,10,3,11,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275844 : Forces 13 101 13 [1,7,0,5,0,9,10,3,11,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step187957 : Forces 13 101 12 [1,7,0,5,0,9,10,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275842⟩, True.intro⟩, step275843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187958 : Forces 13 101 12 [1,7,0,5,0,9,10,3,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117901 : Forces 13 101 11 [1,7,0,5,0,9,10,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187955⟩, True.intro⟩, step187956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187957⟩, step187958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187959 : Forces 13 101 12 [1,7,0,5,0,9,0,3,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275845 : Forces 13 101 13 [1,7,11,5,0,9,0,3,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275846 : Forces 13 101 13 [1,7,11,5,12,9,0,3,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step275847 : Forces 13 101 13 [1,7,11,5,0,9,12,3,10,0,2,4] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step275848 : Forces 13 101 13 [1,7,11,5,0,9,0,3,10,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187960 : Forces 13 101 12 [1,7,11,5,0,9,0,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step275845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275846⟩, True.intro⟩, step275847⟩, True.intro⟩, True.intro⟩, step275848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187961 : Forces 13 101 12 [1,7,0,5,11,9,0,3,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step275849 : Forces 13 101 13 [1,7,0,5,0,9,11,3,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275850 : Forces 13 101 13 [1,7,12,5,0,9,11,3,10,0,2,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step275851 : Forces 13 101 13 [1,7,0,5,12,9,11,3,10,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275852 : Forces 13 101 13 [1,7,0,5,0,9,11,3,10,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step187962 : Forces 13 101 12 [1,7,0,5,0,9,11,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step275849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275850⟩, True.intro⟩, step275851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187963 : Forces 13 101 12 [1,7,0,5,0,9,0,3,10,11,2,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step117902 : Forces 13 101 11 [1,7,0,5,0,9,0,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step187959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187960⟩, True.intro⟩, step187961⟩, True.intro⟩, step187962⟩, True.intro⟩, True.intro⟩, step187963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187964 : Forces 13 101 12 [1,7,0,5,0,9,0,3,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187965 : Forces 13 101 12 [1,7,11,5,0,9,0,3,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step187966 : Forces 13 101 12 [1,7,0,5,11,9,0,3,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361402 : Forces 13 101 14 [1,7,0,5,0,9,11,3,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361403 : Forces 13 101 14 [1,7,13,5,0,9,11,3,0,10,2,4] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step434834 : Forces 13 101 16 [1,7,0,5,13,9,11,3,0,10,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434835 : Forces 13 101 16 [1,7,15,5,13,9,11,3,0,10,2,4] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step434836 : Forces 13 101 16 [1,7,0,5,13,9,11,3,15,10,2,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step410133 : Forces 13 101 15 [1,7,0,5,13,9,11,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step434834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361404 : Forces 13 101 14 [1,7,0,5,13,9,11,3,0,10,2,4] [] Required := by
  refine advance 6 8 ?_ step410133
  decide +kernel

theorem step361405 : Forces 13 101 14 [1,7,0,5,0,9,11,3,13,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step275853 : Forces 13 101 13 [1,7,0,5,0,9,11,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step361402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361403⟩, True.intro⟩, step361404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187967 : Forces 13 101 12 [1,7,0,5,0,9,11,3,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275853
  decide +kernel

theorem step187968 : Forces 13 101 12 [1,7,0,5,0,9,0,3,11,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117903 : Forces 13 101 11 [1,7,0,5,0,9,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step187964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187965⟩, True.intro⟩, step187966⟩, True.intro⟩, step187967⟩, True.intro⟩, step187968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63891 : Forces 13 101 10 [1,7,0,5,0,9,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117899⟩, True.intro⟩, step117900⟩, True.intro⟩, step117901⟩, True.intro⟩, step117902⟩, step117903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117904 : Forces 13 101 11 [1,7,0,5,0,0,9,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step117905 : Forces 13 101 11 [1,7,10,5,0,0,9,3,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step187969 : Forces 13 101 12 [1,7,0,5,10,0,9,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step187970 : Forces 13 101 12 [1,7,11,5,10,0,9,3,0,0,2,4] [] Required := by
  refine priced 5 [(1,p 0xca64a50252722318a),(1,p 0x174c94a0318c)] ?_
  decide +kernel

theorem step187971 : Forces 13 101 12 [1,7,0,5,10,11,9,3,0,0,2,4] [] Required := by
  refine priced 10004 [(870,p 0x32c98940a49c4a4c34518828c2),(217,p 0xca64a5024418820c2),(652,p 0x5294)] ?_
  decide +kernel

theorem step187972 : Forces 13 101 12 [1,7,0,5,10,0,9,3,11,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step187973 : Forces 13 101 12 [1,7,0,5,10,0,9,3,0,11,2,4] [] Required := by
  refine priced 9998 [(833,p 0x64c4a05a4e4c8314418834518828c2),(834,p 0x631820c6)] ?_
  decide +kernel

theorem step117906 : Forces 13 101 11 [1,7,0,5,10,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187970⟩, True.intro⟩, True.intro⟩, step187971⟩, True.intro⟩, True.intro⟩, step187972⟩, step187973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187974 : Forces 13 101 12 [1,7,0,5,0,10,9,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187975 : Forces 13 101 12 [1,7,11,5,0,10,9,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step187976 : Forces 13 101 12 [1,7,0,5,11,10,9,3,0,0,2,4] [] Required := by
  refine priced 10004 [(870,p 0x32c98940a49c4a4c34518828c2),(217,p 0xca64a5024418820c2),(652,p 0x5294)] ?_
  decide +kernel

theorem step187977 : Forces 13 101 12 [1,7,0,5,0,10,9,3,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step410134 : Forces 13 101 15 [1,7,0,5,0,10,9,3,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410135 : Forces 13 101 15 [1,7,14,5,0,10,9,3,0,11,2,4] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step410136 : Forces 13 101 15 [1,7,0,5,14,10,9,3,0,11,2,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step410137 : Forces 13 101 15 [1,7,0,5,0,10,9,3,14,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361406 : Forces 13 101 14 [1,7,0,5,0,10,9,3,0,11,2,4] [] Required := by
  refine splitGap ?_ step410134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410135⟩, True.intro⟩, step410136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275854 : Forces 13 101 13 [1,7,0,5,0,10,9,3,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361406
  decide +kernel

theorem step187978 : Forces 13 101 12 [1,7,0,5,0,10,9,3,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275854
  decide +kernel

theorem step117907 : Forces 13 101 11 [1,7,0,5,0,10,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187975⟩, True.intro⟩, step187976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187977⟩, step187978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117908 : Forces 13 101 11 [1,7,0,5,0,0,9,3,10,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step117909 : Forces 13 101 11 [1,7,0,5,0,0,9,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63892 : Forces 13 101 10 [1,7,0,5,0,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117905⟩, True.intro⟩, step117906⟩, step117907⟩, True.intro⟩, True.intro⟩, step117908⟩, step117909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63893 : Forces 13 101 10 [1,7,0,5,0,0,0,3,9,0,2,4] [] Required := by
  refine priced 9997 [(510,p 0x32629231482e9a2394834518828c2),(306,p 0x3262923148269a2394834518828c2),(204,p 0x3262922d482699a31482c418820c2),(409,p 0x3c631818c6)] ?_
  decide +kernel

theorem step117910 : Forces 13 101 11 [1,7,0,5,0,0,0,3,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step117911 : Forces 13 101 11 [1,7,10,5,0,0,0,3,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step117912 : Forces 13 101 11 [1,7,0,5,10,0,0,3,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step275855 : Forces 13 101 13 [1,7,0,5,0,10,0,3,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275856 : Forces 13 101 13 [1,7,12,5,0,10,0,3,0,9,2,4] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc3462902946),(1,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step361407 : Forces 13 101 14 [1,7,0,5,12,10,0,3,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410138 : Forces 13 101 15 [1,7,13,5,12,10,0,3,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step410139 : Forces 13 101 15 [1,7,13,5,12,10,14,3,0,9,2,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step410140 : Forces 13 101 15 [1,7,13,5,12,10,0,3,14,9,2,4] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step361408 : Forces 13 101 14 [1,7,13,5,12,10,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step410138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410139⟩, True.intro⟩, step410140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410141 : Forces 13 101 15 [1,7,0,5,12,10,13,3,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410142 : Forces 13 101 15 [1,7,14,5,12,10,13,3,0,9,2,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step410143 : Forces 13 101 15 [1,7,0,5,12,10,13,3,14,9,2,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step361409 : Forces 13 101 14 [1,7,0,5,12,10,13,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step410141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361410 : Forces 13 101 14 [1,7,0,5,12,10,0,3,13,9,2,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step275857 : Forces 13 101 13 [1,7,0,5,12,10,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step361407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361409⟩, True.intro⟩, step361410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275858 : Forces 13 101 13 [1,7,0,5,0,10,12,3,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step275859 : Forces 13 101 13 [1,7,0,5,0,10,0,3,12,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step187979 : Forces 13 101 12 [1,7,0,5,0,10,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step275855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275856⟩, True.intro⟩, step275857⟩, True.intro⟩, step275858⟩, True.intro⟩, step275859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117913 : Forces 13 101 11 [1,7,0,5,0,10,0,3,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187979
  decide +kernel

theorem step117914 : Forces 13 101 11 [1,7,0,5,0,0,10,3,0,9,2,4] [] Required := by
  refine priced 10004 [(323,p 0xc98940c49c9a2414834518828c2),(645,p 0xc98940949c89e31482c418820c2),(2258,p 0x34529418c6),(322,p 0x318c)] ?_
  decide +kernel

theorem step117915 : Forces 13 101 11 [1,7,0,5,0,0,0,3,10,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step63894 : Forces 13 101 10 [1,7,0,5,0,0,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step117910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117911⟩, True.intro⟩, step117912⟩, step117913⟩, step117914⟩, True.intro⟩, step117915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30150 : Forces 13 101 9 [1,7,0,5,0,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63889⟩, True.intro⟩, step63890⟩, step63891⟩, step63892⟩, True.intro⟩, step63893⟩, step63894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13878 : Forces 13 101 8 [1,7,0,5,0,0,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30150
  decide +kernel

theorem step13879 : Forces 13 101 8 [1,0,7,5,0,0,0,3,0,0,2,4] [] Required := by
  refine priced 10002 [(179,p 0x6593128329a241481ca3162882),(267,p 0x6593128269a2314818a3162882),(447,p 0x6592d282689e314814a3122082),(178,p 0x65325282689a294814a3122082),(268,p 0x65325282289a294814a3122082),(179,p 0x32992941144d14a4122082)] ?_
  decide +kernel

theorem step13880 : Forces 13 101 8 [1,0,0,5,7,0,0,3,0,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x65931282e99062883106962882),(213,p 0x65931282699062883106962882),(212,p 0x65931282689062883105962882),(426,p 0x6592d282689062873105962882)] ?_
  decide +kernel

theorem step30151 : Forces 13 101 9 [1,0,0,5,0,7,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step117916 : Forces 13 101 11 [1,8,0,5,0,7,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187980 : Forces 13 101 12 [1,8,10,5,0,7,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step187981 : Forces 13 101 12 [1,8,10,5,11,7,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step187982 : Forces 13 101 12 [1,8,10,5,0,7,11,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step187983 : Forces 13 101 12 [1,8,10,5,0,7,0,3,11,0,2,4] [] Required := by
  refine priced 10001 [(612,p 0xc98a48c52099273111ca40c51852882942),(408,p 0x3262922d482649cc3462902946),(409,p 0x18a51320e61a2948)] ?_
  decide +kernel

theorem step187984 : Forces 13 101 12 [1,8,10,5,0,7,0,3,0,11,2,4] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step117917 : Forces 13 101 11 [1,8,10,5,0,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187981⟩, True.intro⟩, step187982⟩, True.intro⟩, step187983⟩, step187984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117918 : Forces 13 101 11 [1,8,0,5,10,7,0,3,0,0,2,4] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step187985 : Forces 13 101 12 [1,8,0,5,0,7,10,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187986 : Forces 13 101 12 [1,8,11,5,0,7,10,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step187987 : Forces 13 101 12 [1,8,0,5,11,7,10,3,0,0,2,4] [] Required := by
  refine priced 10004 [(870,p 0x32c98940a49c4a4c34518828c2),(217,p 0xca64a5024418820c2),(652,p 0x5294)] ?_
  decide +kernel

theorem step187988 : Forces 13 101 12 [1,8,0,5,0,7,10,3,11,0,2,4] [] Required := by
  refine priced 10002 [(645,p 0x64c52462902d4722414834518828c2),(323,p 0x32629231482231482c418820c2)] ?_
  decide +kernel

theorem step187989 : Forces 13 101 12 [1,8,0,5,0,7,10,3,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step117919 : Forces 13 101 11 [1,8,0,5,0,7,10,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187986⟩, True.intro⟩, step187987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187988⟩, step187989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117920 : Forces 13 101 11 [1,8,0,5,0,7,0,3,10,0,2,4] [] Required := by
  refine priced 9997 [(204,p 0x19314918a41724e622414834518828c2),(408,p 0x19314918a41324e622394834518828c2),(510,p 0x19314916a41324e61e31482c418820c2),(307,p 0x739c18c6)] ?_
  decide +kernel

theorem step187990 : Forces 13 101 12 [1,8,0,5,0,7,0,3,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187991 : Forces 13 101 12 [1,8,11,5,0,7,0,3,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step187992 : Forces 13 101 12 [1,8,0,5,11,7,0,3,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361411 : Forces 13 101 14 [1,8,0,5,0,7,11,3,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361412 : Forces 13 101 14 [1,8,13,5,0,7,11,3,0,10,2,4] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step361413 : Forces 13 101 14 [1,8,0,5,13,7,11,3,0,10,2,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step361414 : Forces 13 101 14 [1,8,0,5,0,7,11,3,13,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step275860 : Forces 13 101 13 [1,8,0,5,0,7,11,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step361411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361412⟩, True.intro⟩, step361413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187993 : Forces 13 101 12 [1,8,0,5,0,7,11,3,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275860
  decide +kernel

theorem step187994 : Forces 13 101 12 [1,8,0,5,0,7,0,3,11,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117921 : Forces 13 101 11 [1,8,0,5,0,7,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step187990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187991⟩, True.intro⟩, step187992⟩, True.intro⟩, step187993⟩, True.intro⟩, step187994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63895 : Forces 13 101 10 [1,8,0,5,0,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117917⟩, True.intro⟩, step117918⟩, True.intro⟩, step117919⟩, True.intro⟩, step117920⟩, step117921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30152 : Forces 13 101 9 [1,8,0,5,0,7,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63895
  decide +kernel

theorem step30153 : Forces 13 101 9 [1,0,8,5,0,7,0,3,0,0,2,4] [] Required := by
  refine priced 10001 [(67,p 0x32c98941724e622414818a3162882),(133,p 0x32c98941324e622394818a3162882),(600,p 0x32c98941324e622314818a3122082),(267,p 0x32a92941120e61a314814a3122082),(533,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step30154 : Forces 13 101 9 [1,0,0,5,8,7,0,3,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30155 : Forces 13 101 9 [1,0,0,5,0,7,8,3,0,0,2,4] [] Required := by
  refine priced 10000 [(714,p 0x32c98940b49c4a4c4482906962882),(715,p 0xca64a502c529048e1882)] ?_
  decide +kernel

theorem step30156 : Forces 13 101 9 [1,0,0,5,0,7,0,3,8,0,2,4] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63896 : Forces 13 101 10 [1,0,0,5,0,7,0,3,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step63897 : Forces 13 101 10 [1,9,0,5,0,7,0,3,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63898 : Forces 13 101 10 [1,0,9,5,0,7,0,3,0,8,2,4] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step63899 : Forces 13 101 10 [1,0,0,5,9,7,0,3,0,8,2,4] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step63900 : Forces 13 101 10 [1,0,0,5,0,7,9,3,0,8,2,4] [] Required := by
  refine priced 9998 [(357,p 0xc98940b49c4a4c4482906962882),(714,p 0x64b4a04a4e4462905922082),(715,p 0x529448a1082)] ?_
  decide +kernel

theorem step63901 : Forces 13 101 10 [1,0,0,5,0,7,0,3,9,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30157 : Forces 13 101 9 [1,0,0,5,0,7,0,3,0,8,2,4] [] Required := by
  refine splitGap ?_ step63896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63897⟩, step63898⟩, True.intro⟩, step63899⟩, True.intro⟩, step63900⟩, True.intro⟩, step63901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13881 : Forces 13 101 8 [1,0,0,5,0,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30152⟩, step30153⟩, True.intro⟩, step30154⟩, True.intro⟩, step30155⟩, True.intro⟩, step30156⟩, step30157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13882 : Forces 13 101 8 [1,0,0,5,0,0,7,3,0,0,2,4] [] Required := by
  refine priced 10000 [(714,p 0x65931281693934482906962882),(715,p 0x3299294112c529048e1882)] ?_
  decide +kernel

theorem step13883 : Forces 13 101 8 [1,0,0,5,0,0,0,3,7,0,2,4] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x3c631848a1082),(445,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step13884 : Forces 13 101 8 [1,0,0,5,0,0,0,3,0,7,2,4] [] Required := by
  refine priced 10001 [(556,p 0x3262504d14472906922082),(555,p 0x3262504d13c62905922082),(556,p 0x1134529438a1082),(1111,p 0xf34529438a1082)] ?_
  decide +kernel

theorem step6657 : Forces 13 101 7 [1,0,0,5,0,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step13877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13878⟩, step13879⟩, True.intro⟩, step13880⟩, step13881⟩, step13882⟩, True.intro⟩, step13883⟩, step13884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2728 : Forces 13 101 6 [1,0,0,5,0,0,0,3,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6657
  decide +kernel

theorem step13885 : Forces 13 101 8 [1,0,0,0,5,0,0,3,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
