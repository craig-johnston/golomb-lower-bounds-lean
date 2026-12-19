import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36739 : Forces 13 101 9 [1,4,0,0,0,3,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step36740 : Forces 13 101 9 [1,4,8,0,0,3,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step36741 : Forces 13 101 9 [1,4,0,8,0,3,7,6,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(417,p 0x65954a4a04a4e25261e314824418820c2),(417,p 0x32caa4a5025271e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step36742 : Forces 13 101 9 [1,4,0,0,8,3,7,6,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36743 : Forces 13 101 9 [1,4,0,0,0,3,7,6,8,0,0,2] [] Required := by
  refine priced 10001 [(187,p 0x659314918a40c51c628c55344718838c2),(187,p 0x659314914a40a51c528c4cd24418820c2),(841,p 0xcb262923cd24418820c2),(280,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step77541 : Forces 13 101 10 [1,4,0,0,0,3,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step77542 : Forces 13 101 10 [1,4,9,0,0,3,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step77543 : Forces 13 101 10 [1,4,0,9,0,3,7,6,0,8,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a04a4e252622314824418820c2),(3333,p 0x5ad6)] ?_
  decide +kernel

theorem step77544 : Forces 13 101 10 [1,4,0,0,9,3,7,6,0,8,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step77545 : Forces 13 101 10 [1,4,0,0,0,3,7,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step77546 : Forces 13 101 10 [1,4,0,0,0,3,7,6,0,8,9,2] [] Required := by
  refine priced 10000 [(769,p 0xc96940a49c4a4c44f24418820c2),(1539,p 0x4a523491c318818c2),(769,p 0x94a469218c6),(2308,p 0x2108)] ?_
  decide +kernel

theorem step36744 : Forces 13 101 9 [1,4,0,0,0,3,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step77541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77542⟩, step77543⟩, step77544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77545⟩, True.intro⟩, step77546⟩, True.intro⟩
  decide +kernel

theorem step36745 : Forces 13 101 9 [1,4,0,0,0,3,7,6,0,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16448 : Forces 13 101 8 [1,4,0,0,0,3,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step36739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36740⟩, step36741⟩, step36742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36743⟩, step36744⟩, step36745⟩, True.intro⟩
  decide +kernel

theorem step36746 : Forces 13 101 9 [1,4,0,0,0,3,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step36747 : Forces 13 101 9 [1,4,8,0,0,3,0,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step77547 : Forces 13 101 10 [1,4,0,8,0,3,0,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77548 : Forces 13 101 10 [1,4,9,8,0,3,0,6,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step77549 : Forces 13 101 10 [1,4,0,8,9,3,0,6,7,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step77550 : Forces 13 101 10 [1,4,0,8,0,3,9,6,7,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step77551 : Forces 13 101 10 [1,4,0,8,0,3,0,6,7,9,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137807 : Forces 13 101 11 [1,4,0,8,0,3,0,6,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307248 : Forces 13 101 13 [1,4,10,8,0,3,0,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307249 : Forces 13 101 13 [1,4,10,8,12,3,0,6,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step307250 : Forces 13 101 13 [1,4,10,8,0,3,12,6,7,0,9,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step307251 : Forces 13 101 13 [1,4,10,8,0,3,0,6,7,12,9,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step214657 : Forces 13 101 12 [1,4,10,8,0,3,0,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step307248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307249⟩, True.intro⟩, step307250⟩, True.intro⟩, True.intro⟩, step307251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137808 : Forces 13 101 11 [1,4,10,8,0,3,0,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step214657
  decide +kernel

theorem step137809 : Forces 13 101 11 [1,4,0,8,10,3,0,6,7,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step137810 : Forces 13 101 11 [1,4,0,8,0,3,10,6,7,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step137811 : Forces 13 101 11 [1,4,0,8,0,3,0,6,7,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step77552 : Forces 13 101 10 [1,4,0,8,0,3,0,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step137807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137808⟩, True.intro⟩, step137809⟩, True.intro⟩, step137810⟩, True.intro⟩, True.intro⟩, step137811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36748 : Forces 13 101 9 [1,4,0,8,0,3,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step77547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77548⟩, True.intro⟩, step77549⟩, True.intro⟩, step77550⟩, True.intro⟩, True.intro⟩, step77551⟩, step77552⟩, True.intro⟩
  decide +kernel

theorem step77553 : Forces 13 101 10 [1,4,0,0,8,3,0,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step77554 : Forces 13 101 10 [1,4,9,0,8,3,0,6,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step77555 : Forces 13 101 10 [1,4,0,9,8,3,0,6,7,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step77556 : Forces 13 101 10 [1,4,0,0,8,3,9,6,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step77557 : Forces 13 101 10 [1,4,0,0,8,3,0,6,7,9,0,2] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316918b41528e612728d34618830c2),(333,p 0x3262d4316918b41324e610728d24418820c2)] ?_
  decide +kernel

theorem step77558 : Forces 13 101 10 [1,4,0,0,8,3,0,6,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36749 : Forces 13 101 9 [1,4,0,0,8,3,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step77553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77554⟩, step77555⟩, True.intro⟩, True.intro⟩, step77556⟩, True.intro⟩, True.intro⟩, step77557⟩, step77558⟩, True.intro⟩
  decide +kernel

theorem step36750 : Forces 13 101 9 [1,4,0,0,0,3,8,6,7,0,0,2] [] Required := by
  refine priced 10001 [(187,p 0x659314918a40c51c628c55344718838c2),(187,p 0x659314914a40a51c528c4cd24418820c2),(841,p 0xcb262923cd24418820c2),(280,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step36751 : Forces 13 101 9 [1,4,0,0,0,3,0,6,7,8,0,2] [] Required := by
  refine priced 10001 [(268,p 0x64c5a862d231682a51cc4cd34618830c2),(89,p 0x64c5a862d231682a49cc44d2c418820c2),(804,p 0x64c5a862d231682649cc3cd2c418820c2),(89,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step77559 : Forces 13 101 10 [1,4,0,0,0,3,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77560 : Forces 13 101 10 [1,4,9,0,0,3,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step214658 : Forces 13 101 12 [1,4,0,9,0,3,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307252 : Forces 13 101 13 [1,4,11,9,0,3,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307253 : Forces 13 101 13 [1,4,11,9,12,3,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307254 : Forces 13 101 13 [1,4,11,9,0,3,12,6,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step307255 : Forces 13 101 13 [1,4,11,9,0,3,0,6,7,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step214659 : Forces 13 101 12 [1,4,11,9,0,3,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step307252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307253⟩, True.intro⟩, step307254⟩, True.intro⟩, True.intro⟩, step307255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307256 : Forces 13 101 13 [1,4,0,9,11,3,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307257 : Forces 13 101 13 [1,4,12,9,11,3,0,6,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307258 : Forces 13 101 13 [1,4,0,9,11,3,12,6,7,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step307259 : Forces 13 101 13 [1,4,0,9,11,3,0,6,7,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step214660 : Forces 13 101 12 [1,4,0,9,11,3,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step307256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307258⟩, True.intro⟩, True.intro⟩, step307259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307260 : Forces 13 101 13 [1,4,0,9,0,3,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307261 : Forces 13 101 13 [1,4,12,9,0,3,11,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step307262 : Forces 13 101 13 [1,4,0,9,12,3,11,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step307263 : Forces 13 101 13 [1,4,0,9,0,3,11,6,7,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step214661 : Forces 13 101 12 [1,4,0,9,0,3,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step307260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307261⟩, True.intro⟩, step307262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214662 : Forces 13 101 12 [1,4,0,9,0,3,0,6,7,11,8,2] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step137812 : Forces 13 101 11 [1,4,0,9,0,3,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step214658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214659⟩, True.intro⟩, step214660⟩, True.intro⟩, step214661⟩, True.intro⟩, True.intro⟩, step214662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77561 : Forces 13 101 10 [1,4,0,9,0,3,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137812
  decide +kernel

theorem step214663 : Forces 13 101 12 [1,4,0,0,9,3,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step419790 : Forces 13 101 15 [1,4,11,0,9,3,0,6,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step419791 : Forces 13 101 15 [1,4,11,14,9,3,0,6,7,0,8,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step419792 : Forces 13 101 15 [1,4,11,0,9,3,14,6,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449970 : Forces 13 101 18 [1,4,11,0,9,3,0,6,7,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449971 : Forces 13 101 18 [1,4,11,17,9,3,0,6,7,14,8,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step449972 : Forces 13 101 18 [1,4,11,0,9,3,17,6,7,14,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step447041 : Forces 13 101 17 [1,4,11,0,9,3,0,6,7,14,8,2] [] Required := by
  refine splitGap ?_ step449970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449971⟩, True.intro⟩, True.intro⟩, step449972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439168 : Forces 13 101 16 [1,4,11,0,9,3,0,6,7,14,8,2] [] Required := by
  refine advance 0 3 ?_ step447041
  decide +kernel

theorem step419793 : Forces 13 101 15 [1,4,11,0,9,3,0,6,7,14,8,2] [] Required := by
  refine advance 1 3 ?_ step439168
  decide +kernel

theorem step379762 : Forces 13 101 14 [1,4,11,0,9,3,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step419790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419791⟩, True.intro⟩, True.intro⟩, step419792⟩, True.intro⟩, True.intro⟩, step419793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307264 : Forces 13 101 13 [1,4,11,0,9,3,0,6,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step379762
  decide +kernel

theorem step214664 : Forces 13 101 12 [1,4,11,0,9,3,0,6,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step307264
  decide +kernel

theorem step214665 : Forces 13 101 12 [1,4,0,11,9,3,0,6,7,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step214666 : Forces 13 101 12 [1,4,0,0,9,3,11,6,7,0,8,2] [] Required := by
  refine priced 9999 [(465,p 0xc98a48c520628e314614a29334618830c2),(155,p 0x64c5246290294714a31134618830c2),(853,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step419794 : Forces 13 101 15 [1,4,0,0,9,3,0,6,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step419795 : Forces 13 101 15 [1,4,14,0,9,3,0,6,7,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step419796 : Forces 13 101 15 [1,4,0,14,9,3,0,6,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step419797 : Forces 13 101 15 [1,4,0,0,9,3,14,6,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step379763 : Forces 13 101 14 [1,4,0,0,9,3,0,6,7,11,8,2] [] Required := by
  refine splitGap ?_ step419794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419795⟩, step419796⟩, True.intro⟩, True.intro⟩, step419797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307265 : Forces 13 101 13 [1,4,0,0,9,3,0,6,7,11,8,2] [] Required := by
  refine advance 7 9 ?_ step379763
  decide +kernel

theorem step214667 : Forces 13 101 12 [1,4,0,0,9,3,0,6,7,11,8,2] [] Required := by
  refine advance 4 6 ?_ step307265
  decide +kernel

theorem step137813 : Forces 13 101 11 [1,4,0,0,9,3,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step214663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214664⟩, step214665⟩, True.intro⟩, True.intro⟩, step214666⟩, True.intro⟩, True.intro⟩, step214667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77562 : Forces 13 101 10 [1,4,0,0,9,3,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137813
  decide +kernel

theorem step77563 : Forces 13 101 10 [1,4,0,0,0,3,9,6,7,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step77564 : Forces 13 101 10 [1,4,0,0,0,3,0,6,7,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step36752 : Forces 13 101 9 [1,4,0,0,0,3,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step77559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77560⟩, step77561⟩, step77562⟩, True.intro⟩, step77563⟩, True.intro⟩, True.intro⟩, step77564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16449 : Forces 13 101 8 [1,4,0,0,0,3,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step36746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36747⟩, step36748⟩, step36749⟩, True.intro⟩, step36750⟩, True.intro⟩, True.intro⟩, step36751⟩, step36752⟩, True.intro⟩
  decide +kernel

theorem step36753 : Forces 13 101 9 [1,4,0,0,0,3,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77565 : Forces 13 101 10 [1,4,8,0,0,3,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77566 : Forces 13 101 10 [1,4,8,9,0,3,0,6,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77567 : Forces 13 101 10 [1,4,8,0,9,3,0,6,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step77568 : Forces 13 101 10 [1,4,8,0,0,3,9,6,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step77569 : Forces 13 101 10 [1,4,8,0,0,3,0,6,9,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step137814 : Forces 13 101 11 [1,4,8,0,0,3,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step137815 : Forces 13 101 11 [1,4,8,10,0,3,0,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step137816 : Forces 13 101 11 [1,4,8,0,10,3,0,6,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step137817 : Forces 13 101 11 [1,4,8,0,0,3,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step137818 : Forces 13 101 11 [1,4,8,0,0,3,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step77570 : Forces 13 101 10 [1,4,8,0,0,3,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step137814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137815⟩, step137816⟩, True.intro⟩, step137817⟩, True.intro⟩, step137818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36754 : Forces 13 101 9 [1,4,8,0,0,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step77565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77566⟩, step77567⟩, True.intro⟩, step77568⟩, True.intro⟩, step77569⟩, True.intro⟩, step77570⟩, True.intro⟩
  decide +kernel

theorem step77571 : Forces 13 101 10 [1,4,0,8,0,3,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77572 : Forces 13 101 10 [1,4,9,8,0,3,0,6,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77573 : Forces 13 101 10 [1,4,0,8,9,3,0,6,0,7,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step137819 : Forces 13 101 11 [1,4,0,8,0,3,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137820 : Forces 13 101 11 [1,4,10,8,0,3,9,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137821 : Forces 13 101 11 [1,4,0,8,10,3,9,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step137822 : Forces 13 101 11 [1,4,0,8,0,3,9,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step137823 : Forces 13 101 11 [1,4,0,8,0,3,9,6,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77574 : Forces 13 101 10 [1,4,0,8,0,3,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step137819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137820⟩, True.intro⟩, step137821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137822⟩, True.intro⟩, step137823⟩, True.intro⟩
  decide +kernel

theorem step77575 : Forces 13 101 10 [1,4,0,8,0,3,0,6,9,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137824 : Forces 13 101 11 [1,4,0,8,0,3,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137825 : Forces 13 101 11 [1,4,10,8,0,3,0,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step137826 : Forces 13 101 11 [1,4,0,8,10,3,0,6,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step137827 : Forces 13 101 11 [1,4,0,8,0,3,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step137828 : Forces 13 101 11 [1,4,0,8,0,3,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step77576 : Forces 13 101 10 [1,4,0,8,0,3,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step137824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137825⟩, True.intro⟩, step137826⟩, True.intro⟩, step137827⟩, True.intro⟩, step137828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36755 : Forces 13 101 9 [1,4,0,8,0,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step77571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77572⟩, True.intro⟩, step77573⟩, True.intro⟩, step77574⟩, True.intro⟩, step77575⟩, True.intro⟩, step77576⟩, True.intro⟩
  decide +kernel

theorem step77577 : Forces 13 101 10 [1,4,0,0,8,3,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step137829 : Forces 13 101 11 [1,4,9,0,8,3,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step137830 : Forces 13 101 11 [1,4,9,10,8,3,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step137831 : Forces 13 101 11 [1,4,9,0,8,3,10,6,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step137832 : Forces 13 101 11 [1,4,9,0,8,3,0,6,10,7,0,2] [] Required := by
  refine priced 10000 [(455,p 0x19316a18b48c5a0a92730939468c41862083102),(454,p 0x19316a18b48c5a0a92730839468c41852082902),(1364,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step439169 : Forces 13 101 16 [1,4,9,0,8,3,0,6,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447042 : Forces 13 101 17 [1,4,9,15,8,3,0,6,0,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447043 : Forces 13 101 17 [1,4,9,15,8,3,16,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step447044 : Forces 13 101 17 [1,4,9,15,8,3,0,6,16,7,10,2] [] Required := by
  refine collision 2 6 8 12 35 ?_
  decide +kernel

theorem step439170 : Forces 13 101 16 [1,4,9,15,8,3,0,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step447042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447043⟩, True.intro⟩, step447044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439171 : Forces 13 101 16 [1,4,9,0,8,3,15,6,0,7,10,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step447045 : Forces 13 101 17 [1,4,9,0,8,3,0,6,15,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447046 : Forces 13 101 17 [1,4,9,16,8,3,0,6,15,7,10,2] [] Required := by
  refine collision 1 6 7 12 40 ?_
  decide +kernel

theorem step447047 : Forces 13 101 17 [1,4,9,0,8,3,16,6,15,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439172 : Forces 13 101 16 [1,4,9,0,8,3,0,6,15,7,10,2] [] Required := by
  refine splitGap ?_ step447045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447046⟩, True.intro⟩, True.intro⟩, step447047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419798 : Forces 13 101 15 [1,4,9,0,8,3,0,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step439169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439170⟩, True.intro⟩, True.intro⟩, step439171⟩, True.intro⟩, step439172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379764 : Forces 13 101 14 [1,4,9,0,8,3,0,6,0,7,10,2] [] Required := by
  refine advance 0 3 ?_ step419798
  decide +kernel

theorem step307266 : Forces 13 101 13 [1,4,9,0,8,3,0,6,0,7,10,2] [] Required := by
  refine advance 1 3 ?_ step379764
  decide +kernel

theorem step214668 : Forces 13 101 12 [1,4,9,0,8,3,0,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step307266
  decide +kernel

theorem step137833 : Forces 13 101 11 [1,4,9,0,8,3,0,6,0,7,10,2] [] Required := by
  refine advance 4 6 ?_ step214668
  decide +kernel

theorem step77578 : Forces 13 101 10 [1,4,9,0,8,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step137829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137830⟩, True.intro⟩, True.intro⟩, step137831⟩, True.intro⟩, step137832⟩, True.intro⟩, step137833⟩, True.intro⟩
  decide +kernel

theorem step77579 : Forces 13 101 10 [1,4,0,9,8,3,0,6,0,7,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step77580 : Forces 13 101 10 [1,4,0,0,8,3,9,6,0,7,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step137834 : Forces 13 101 11 [1,4,0,0,8,3,0,6,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step137835 : Forces 13 101 11 [1,4,10,0,8,3,0,6,9,7,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step137836 : Forces 13 101 11 [1,4,0,10,8,3,0,6,9,7,0,2] [] Required := by
  refine priced 10004 [(732,p 0x19316a18b48c5a0a94730939439c834618830c2),(244,p 0x3262d444839839ca1c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step137837 : Forces 13 101 11 [1,4,0,0,8,3,10,6,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step379765 : Forces 13 101 14 [1,4,0,0,8,3,0,6,9,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379766 : Forces 13 101 14 [1,4,13,0,8,3,0,6,9,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step379767 : Forces 13 101 14 [1,4,0,13,8,3,0,6,9,7,10,2] [] Required := by
  refine priced 12 [(1,p 0xa94730939439c834618830c2)] ?_
  decide +kernel

theorem step379768 : Forces 13 101 14 [1,4,0,0,8,3,13,6,9,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step307267 : Forces 13 101 13 [1,4,0,0,8,3,0,6,9,7,10,2] [] Required := by
  refine splitGap ?_ step379765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379766⟩, step379767⟩, True.intro⟩, True.intro⟩, step379768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214669 : Forces 13 101 12 [1,4,0,0,8,3,0,6,9,7,10,2] [] Required := by
  refine advance 10 12 ?_ step307267
  decide +kernel

theorem step137838 : Forces 13 101 11 [1,4,0,0,8,3,0,6,9,7,10,2] [] Required := by
  refine advance 4 6 ?_ step214669
  decide +kernel

theorem step77581 : Forces 13 101 10 [1,4,0,0,8,3,0,6,9,7,0,2] [] Required := by
  refine splitGap ?_ step137834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137835⟩, step137836⟩, True.intro⟩, True.intro⟩, step137837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137838⟩, True.intro⟩
  decide +kernel

theorem step77582 : Forces 13 101 10 [1,4,0,0,8,3,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36756 : Forces 13 101 9 [1,4,0,0,8,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step77577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77578⟩, step77579⟩, True.intro⟩, True.intro⟩, step77580⟩, True.intro⟩, step77581⟩, True.intro⟩, step77582⟩, True.intro⟩
  decide +kernel

theorem step77583 : Forces 13 101 10 [1,4,0,0,0,3,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step77584 : Forces 13 101 10 [1,4,9,0,0,3,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step137839 : Forces 13 101 11 [1,4,0,9,0,3,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137840 : Forces 13 101 11 [1,4,10,9,0,3,8,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step137841 : Forces 13 101 11 [1,4,0,9,10,3,8,6,0,7,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step137842 : Forces 13 101 11 [1,4,0,9,0,3,8,6,10,7,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step137843 : Forces 13 101 11 [1,4,0,9,0,3,8,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step77585 : Forces 13 101 10 [1,4,0,9,0,3,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step137839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137840⟩, True.intro⟩, step137841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137842⟩, True.intro⟩, step137843⟩, True.intro⟩
  decide +kernel

theorem step77586 : Forces 13 101 10 [1,4,0,0,9,3,8,6,0,7,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step77587 : Forces 13 101 10 [1,4,0,0,0,3,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step77588 : Forces 13 101 10 [1,4,0,0,0,3,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36757 : Forces 13 101 9 [1,4,0,0,0,3,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step77583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77584⟩, step77585⟩, step77586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77587⟩, True.intro⟩, step77588⟩, True.intro⟩
  decide +kernel

theorem step36758 : Forces 13 101 9 [1,4,0,0,0,3,0,6,8,7,0,2] [] Required := by
  refine priced 10001 [(268,p 0x64c5a862d231682a51cc4cd34618830c2),(89,p 0x64c5a862d231682a49cc44d2c418820c2),(804,p 0x64c5a862d231682649cc3cd2c418820c2),(89,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step77589 : Forces 13 101 10 [1,4,0,0,0,3,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step214670 : Forces 13 101 12 [1,4,9,0,0,3,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step214671 : Forces 13 101 12 [1,4,9,11,0,3,0,6,0,7,8,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step214672 : Forces 13 101 12 [1,4,9,0,11,3,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step214673 : Forces 13 101 12 [1,4,9,0,0,3,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step214674 : Forces 13 101 12 [1,4,9,0,0,3,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137844 : Forces 13 101 11 [1,4,9,0,0,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step214670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214671⟩, step214672⟩, True.intro⟩, step214673⟩, True.intro⟩, step214674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77590 : Forces 13 101 10 [1,4,9,0,0,3,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137844
  decide +kernel

theorem step214675 : Forces 13 101 12 [1,4,0,9,0,3,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214676 : Forces 13 101 12 [1,4,11,9,0,3,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307268 : Forces 13 101 13 [1,4,0,9,11,3,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307269 : Forces 13 101 13 [1,4,12,9,11,3,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307270 : Forces 13 101 13 [1,4,0,9,11,3,12,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step379769 : Forces 13 101 14 [1,4,0,9,11,3,0,6,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step379770 : Forces 13 101 14 [1,4,13,9,11,3,0,6,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379771 : Forces 13 101 14 [1,4,0,9,11,3,13,6,12,7,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step307271 : Forces 13 101 13 [1,4,0,9,11,3,0,6,12,7,8,2] [] Required := by
  refine splitGap ?_ step379769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214677 : Forces 13 101 12 [1,4,0,9,11,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step307268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307270⟩, True.intro⟩, step307271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214678 : Forces 13 101 12 [1,4,0,9,0,3,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step214679 : Forces 13 101 12 [1,4,0,9,0,3,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137845 : Forces 13 101 11 [1,4,0,9,0,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step214675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214676⟩, True.intro⟩, step214677⟩, True.intro⟩, step214678⟩, True.intro⟩, step214679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77591 : Forces 13 101 10 [1,4,0,9,0,3,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137845
  decide +kernel

theorem step214680 : Forces 13 101 12 [1,4,0,0,9,3,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214681 : Forces 13 101 12 [1,4,11,0,9,3,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step379772 : Forces 13 101 14 [1,4,0,11,9,3,0,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step379773 : Forces 13 101 14 [1,4,13,11,9,3,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419799 : Forces 13 101 15 [1,4,0,11,9,3,13,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419800 : Forces 13 101 15 [1,4,14,11,9,3,13,6,0,7,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step419801 : Forces 13 101 15 [1,4,0,11,9,3,13,6,14,7,8,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step379774 : Forces 13 101 14 [1,4,0,11,9,3,13,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step419799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379775 : Forces 13 101 14 [1,4,0,11,9,3,0,6,13,7,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step307272 : Forces 13 101 13 [1,4,0,11,9,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step379772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379774⟩, True.intro⟩, step379775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214682 : Forces 13 101 12 [1,4,0,11,9,3,0,6,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step307272
  decide +kernel

theorem step214683 : Forces 13 101 12 [1,4,0,0,9,3,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step214684 : Forces 13 101 12 [1,4,0,0,9,3,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137846 : Forces 13 101 11 [1,4,0,0,9,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step214680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214681⟩, step214682⟩, True.intro⟩, True.intro⟩, step214683⟩, True.intro⟩, step214684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77592 : Forces 13 101 10 [1,4,0,0,9,3,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137846
  decide +kernel

theorem step77593 : Forces 13 101 10 [1,4,0,0,0,3,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step77594 : Forces 13 101 10 [1,4,0,0,0,3,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step36759 : Forces 13 101 9 [1,4,0,0,0,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step77589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77590⟩, step77591⟩, step77592⟩, True.intro⟩, step77593⟩, True.intro⟩, step77594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16450 : Forces 13 101 8 [1,4,0,0,0,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step36753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36754⟩, step36755⟩, step36756⟩, True.intro⟩, step36757⟩, True.intro⟩, step36758⟩, True.intro⟩, step36759⟩, True.intro⟩
  decide +kernel

end Pure13L101
