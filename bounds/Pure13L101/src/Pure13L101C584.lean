import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29698 : Forces 13 101 9 [1,0,0,3,0,5,0,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step116947 : Forces 13 101 11 [1,8,0,3,0,5,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116948 : Forces 13 101 11 [1,8,10,3,0,5,0,7,0,0,2,4] [] Required := by
  refine priced 10000 [(588,p 0x1964c4a0992730f1ca40c51852882942),(588,p 0x32b92941320e61a3148),(589,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step116949 : Forces 13 101 11 [1,8,0,3,10,5,0,7,0,0,2,4] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step186564 : Forces 13 101 12 [1,8,0,3,0,5,10,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186565 : Forces 13 101 12 [1,8,11,3,0,5,10,7,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step186566 : Forces 13 101 12 [1,8,0,3,11,5,10,7,0,0,2,4] [] Required := by
  refine priced 10002 [(208,p 0x32c98940949c4a4c34618830c2),(625,p 0x32c98940949c4a4c2c518828c2),(209,p 0x1964b4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step275024 : Forces 13 101 13 [1,8,0,3,0,5,10,7,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275025 : Forces 13 101 13 [1,8,12,3,0,5,10,7,11,0,2,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step275026 : Forces 13 101 13 [1,8,0,3,12,5,10,7,11,0,2,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step275027 : Forces 13 101 13 [1,8,0,3,0,5,10,7,11,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step186567 : Forces 13 101 12 [1,8,0,3,0,5,10,7,11,0,2,4] [] Required := by
  refine splitGap ?_ step275024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275025⟩, True.intro⟩, step275026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186568 : Forces 13 101 12 [1,8,0,3,0,5,10,7,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step116950 : Forces 13 101 11 [1,8,0,3,0,5,10,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186565⟩, True.intro⟩, step186566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186567⟩, step186568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186569 : Forces 13 101 12 [1,8,0,3,0,5,0,7,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186570 : Forces 13 101 12 [1,8,11,3,0,5,0,7,10,0,2,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step186571 : Forces 13 101 12 [1,8,0,3,11,5,0,7,10,0,2,4] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step275028 : Forces 13 101 13 [1,8,0,3,0,5,11,7,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275029 : Forces 13 101 13 [1,8,12,3,0,5,11,7,10,0,2,4] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step275030 : Forces 13 101 13 [1,8,0,3,12,5,11,7,10,0,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step275031 : Forces 13 101 13 [1,8,0,3,0,5,11,7,10,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step186572 : Forces 13 101 12 [1,8,0,3,0,5,11,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step275028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275029⟩, True.intro⟩, step275030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186573 : Forces 13 101 12 [1,8,0,3,0,5,0,7,10,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116951 : Forces 13 101 11 [1,8,0,3,0,5,0,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step186569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186570⟩, True.intro⟩, step186571⟩, True.intro⟩, step186572⟩, True.intro⟩, True.intro⟩, step186573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186574 : Forces 13 101 12 [1,8,0,3,0,5,0,7,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186575 : Forces 13 101 12 [1,8,11,3,0,5,0,7,0,10,2,4] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step186576 : Forces 13 101 12 [1,8,0,3,11,5,0,7,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step186577 : Forces 13 101 12 [1,8,0,3,0,5,11,7,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step186578 : Forces 13 101 12 [1,8,0,3,0,5,0,7,11,10,2,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step116952 : Forces 13 101 11 [1,8,0,3,0,5,0,7,0,10,2,4] [] Required := by
  refine splitGap ?_ step186574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186575⟩, True.intro⟩, step186576⟩, True.intro⟩, step186577⟩, True.intro⟩, step186578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63251 : Forces 13 101 10 [1,8,0,3,0,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step116947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116948⟩, True.intro⟩, step116949⟩, True.intro⟩, step116950⟩, True.intro⟩, step116951⟩, step116952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29699 : Forces 13 101 9 [1,8,0,3,0,5,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63251
  decide +kernel

theorem step29700 : Forces 13 101 9 [1,0,8,3,0,5,0,7,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x32c98941324e622394818a3162882),(2,p 0x32c98941324e622394818a3122082),(1,p 0x32c98941324e61e314818a3122082),(2,p 0x32a92941120e61a294814a3122082),(2,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step29701 : Forces 13 101 9 [1,0,0,3,8,5,0,7,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step63252 : Forces 13 101 10 [1,0,0,3,0,5,8,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step186579 : Forces 13 101 12 [1,9,0,3,0,5,8,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186580 : Forces 13 101 12 [1,9,11,3,0,5,8,7,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step186581 : Forces 13 101 12 [1,9,0,3,11,5,8,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step186582 : Forces 13 101 12 [1,9,0,3,0,5,8,7,11,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step186583 : Forces 13 101 12 [1,9,0,3,0,5,8,7,0,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step116953 : Forces 13 101 11 [1,9,0,3,0,5,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186580⟩, True.intro⟩, step186581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186582⟩, step186583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63253 : Forces 13 101 10 [1,9,0,3,0,5,8,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116953
  decide +kernel

theorem step63254 : Forces 13 101 10 [1,0,9,3,0,5,8,7,0,0,2,4] [] Required := by
  refine priced 9996 [(270,p 0x1964c4a0624e2d2622414820a31a3082),(135,p 0x1964a4a04a4e25261e394818a3122082),(676,p 0x659252812938f18a4122082),(405,p 0x32992940d14a4122082)] ?_
  decide +kernel

theorem step63255 : Forces 13 101 10 [1,0,0,3,9,5,8,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step63256 : Forces 13 101 10 [1,0,0,3,0,5,8,7,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63257 : Forces 13 101 10 [1,0,0,3,0,5,8,7,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29702 : Forces 13 101 9 [1,0,0,3,0,5,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63253⟩, step63254⟩, True.intro⟩, step63255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63256⟩, step63257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29703 : Forces 13 101 9 [1,0,0,3,0,5,0,7,8,0,2,4] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63258 : Forces 13 101 10 [1,0,0,3,0,5,0,7,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step63259 : Forces 13 101 10 [1,9,0,3,0,5,0,7,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63260 : Forces 13 101 10 [1,0,9,3,0,5,0,7,0,8,2,4] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e394818a3122082),(1111,p 0xc92941120e61a314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step63261 : Forces 13 101 10 [1,0,0,3,9,5,0,7,0,8,2,4] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step63262 : Forces 13 101 10 [1,0,0,3,0,5,9,7,0,8,2,4] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step63263 : Forces 13 101 10 [1,0,0,3,0,5,0,7,9,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step29704 : Forces 13 101 9 [1,0,0,3,0,5,0,7,0,8,2,4] [] Required := by
  refine splitGap ?_ step63258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63259⟩, step63260⟩, True.intro⟩, step63261⟩, True.intro⟩, step63262⟩, True.intro⟩, step63263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13666 : Forces 13 101 8 [1,0,0,3,0,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29699⟩, step29700⟩, True.intro⟩, step29701⟩, True.intro⟩, step29702⟩, True.intro⟩, step29703⟩, step29704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13667 : Forces 13 101 8 [1,0,0,3,0,5,0,0,7,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082)] ?_
  decide +kernel

theorem step13668 : Forces 13 101 8 [1,0,0,3,0,5,0,0,0,7,2,4] [] Required := by
  refine priced 9999 [(333,p 0x32ba641cc3c72905922082),(1000,p 0x32ba241cc3c72905922082),(334,p 0x268a239cc2c529048a1082),(666,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step13669 : Forces 13 101 8 [1,0,0,3,0,0,5,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step63264 : Forces 13 101 10 [1,7,0,3,0,0,5,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step63265 : Forces 13 101 10 [1,7,9,3,0,0,5,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step116954 : Forces 13 101 11 [1,7,0,3,9,0,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step116955 : Forces 13 101 11 [1,7,10,3,9,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step116956 : Forces 13 101 11 [1,7,0,3,9,10,5,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step186584 : Forces 13 101 12 [1,7,0,3,9,0,5,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step186585 : Forces 13 101 12 [1,7,11,3,9,0,5,10,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step186586 : Forces 13 101 12 [1,7,0,3,9,11,5,10,0,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x32c98940b49c4a4c34518828c2),(833,p 0x196494a04a4e2c418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step186587 : Forces 13 101 12 [1,7,0,3,9,0,5,10,11,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831441882c518828c2),(371,p 0x64c5245a904c831439882c518828c2),(370,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step409883 : Forces 13 101 15 [1,7,0,3,9,0,5,10,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409884 : Forces 13 101 15 [1,7,14,3,9,0,5,10,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step445391 : Forces 13 101 17 [1,7,0,3,9,14,5,10,0,11,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445392 : Forces 13 101 17 [1,7,16,3,9,14,5,10,0,11,2,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step445393 : Forces 13 101 17 [1,7,0,3,9,14,5,10,16,11,2,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step434766 : Forces 13 101 16 [1,7,0,3,9,14,5,10,0,11,2,4] [] Required := by
  refine splitGap ?_ step445391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409885 : Forces 13 101 15 [1,7,0,3,9,14,5,10,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step434766
  decide +kernel

theorem step409886 : Forces 13 101 15 [1,7,0,3,9,0,5,10,14,11,2,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step361023 : Forces 13 101 14 [1,7,0,3,9,0,5,10,0,11,2,4] [] Required := by
  refine splitGap ?_ step409883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409884⟩, True.intro⟩, True.intro⟩, step409885⟩, True.intro⟩, True.intro⟩, step409886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275032 : Forces 13 101 13 [1,7,0,3,9,0,5,10,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361023
  decide +kernel

theorem step186588 : Forces 13 101 12 [1,7,0,3,9,0,5,10,0,11,2,4] [] Required := by
  refine advance 3 5 ?_ step275032
  decide +kernel

theorem step116957 : Forces 13 101 11 [1,7,0,3,9,0,5,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186585⟩, True.intro⟩, True.intro⟩, step186586⟩, True.intro⟩, True.intro⟩, step186587⟩, step186588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116958 : Forces 13 101 11 [1,7,0,3,9,0,5,0,10,0,2,4] [] Required := by
  refine priced 200 [(8,p 0x193149325a0e4c8314418834518828c2),(3,p 0x193149325a0e44731439882c518828c2),(1,p 0x1931492a4a0e44731439882c518828c2),(12,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step116959 : Forces 13 101 11 [1,7,0,3,9,0,5,0,0,10,2,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step63266 : Forces 13 101 10 [1,7,0,3,9,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116955⟩, True.intro⟩, True.intro⟩, step116956⟩, True.intro⟩, step116957⟩, step116958⟩, step116959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116960 : Forces 13 101 11 [1,7,0,3,0,9,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116961 : Forces 13 101 11 [1,7,10,3,0,9,5,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step116962 : Forces 13 101 11 [1,7,0,3,10,9,5,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step186589 : Forces 13 101 12 [1,7,0,3,0,9,5,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186590 : Forces 13 101 12 [1,7,11,3,0,9,5,10,0,0,2,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step186591 : Forces 13 101 12 [1,7,0,3,11,9,5,10,0,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step275033 : Forces 13 101 13 [1,7,0,3,0,9,5,10,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275034 : Forces 13 101 13 [1,7,12,3,0,9,5,10,11,0,2,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step275035 : Forces 13 101 13 [1,7,0,3,12,9,5,10,11,0,2,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step275036 : Forces 13 101 13 [1,7,0,3,0,9,5,10,11,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step186592 : Forces 13 101 12 [1,7,0,3,0,9,5,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step275033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275034⟩, True.intro⟩, step275035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275037 : Forces 13 101 13 [1,7,0,3,0,9,5,10,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step275038 : Forces 13 101 13 [1,7,12,3,0,9,5,10,0,11,2,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step275039 : Forces 13 101 13 [1,7,0,3,12,9,5,10,0,11,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275040 : Forces 13 101 13 [1,7,0,3,0,9,5,10,12,11,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186593 : Forces 13 101 12 [1,7,0,3,0,9,5,10,0,11,2,4] [] Required := by
  refine splitGap ?_ step275037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275038⟩, True.intro⟩, step275039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116963 : Forces 13 101 11 [1,7,0,3,0,9,5,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186590⟩, True.intro⟩, step186591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186592⟩, step186593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186594 : Forces 13 101 12 [1,7,0,3,0,9,5,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step186595 : Forces 13 101 12 [1,7,11,3,0,9,5,0,10,0,2,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step186596 : Forces 13 101 12 [1,7,0,3,11,9,5,0,10,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step275041 : Forces 13 101 13 [1,7,0,3,0,9,5,11,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275042 : Forces 13 101 13 [1,7,12,3,0,9,5,11,10,0,2,4] [] Required := by
  refine priced 10002 [(833,p 0x3262923c72902946),(834,p 0x1931491e3148)] ?_
  decide +kernel

theorem step275043 : Forces 13 101 13 [1,7,0,3,12,9,5,11,10,0,2,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step275044 : Forces 13 101 13 [1,7,0,3,0,9,5,11,10,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step186597 : Forces 13 101 12 [1,7,0,3,0,9,5,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step275041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275042⟩, True.intro⟩, step275043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186598 : Forces 13 101 12 [1,7,0,3,0,9,5,0,10,11,2,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step116964 : Forces 13 101 11 [1,7,0,3,0,9,5,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186595⟩, True.intro⟩, step186596⟩, True.intro⟩, True.intro⟩, step186597⟩, True.intro⟩, step186598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186599 : Forces 13 101 12 [1,7,0,3,0,9,5,0,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step186600 : Forces 13 101 12 [1,7,11,3,0,9,5,0,0,10,2,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step186601 : Forces 13 101 12 [1,7,0,3,11,9,5,0,0,10,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step186602 : Forces 13 101 12 [1,7,0,3,0,9,5,11,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step186603 : Forces 13 101 12 [1,7,0,3,0,9,5,0,11,10,2,4] [] Required := by
  refine priced 10001 [(526,p 0x2e4a0e21061e39482c418820c2),(527,p 0x2e4a0e21061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step116965 : Forces 13 101 11 [1,7,0,3,0,9,5,0,0,10,2,4] [] Required := by
  refine splitGap ?_ step186599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186600⟩, True.intro⟩, step186601⟩, True.intro⟩, True.intro⟩, step186602⟩, step186603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63267 : Forces 13 101 10 [1,7,0,3,0,9,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116961⟩, True.intro⟩, step116962⟩, True.intro⟩, True.intro⟩, step116963⟩, step116964⟩, step116965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116966 : Forces 13 101 11 [1,7,0,3,0,0,5,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step116967 : Forces 13 101 11 [1,7,10,3,0,0,5,9,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step186604 : Forces 13 101 12 [1,7,0,3,10,0,5,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step186605 : Forces 13 101 12 [1,7,11,3,10,0,5,9,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186606 : Forces 13 101 12 [1,7,0,3,10,11,5,9,0,0,2,4] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step186607 : Forces 13 101 12 [1,7,0,3,10,0,5,9,11,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831441882c518828c2),(371,p 0x64c5245a904c831439882c518828c2),(370,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step186608 : Forces 13 101 12 [1,7,0,3,10,0,5,9,0,11,2,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step116968 : Forces 13 101 11 [1,7,0,3,10,0,5,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step186604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186605⟩, True.intro⟩, True.intro⟩, step186606⟩, True.intro⟩, True.intro⟩, step186607⟩, step186608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186609 : Forces 13 101 12 [1,7,0,3,0,10,5,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186610 : Forces 13 101 12 [1,7,11,3,0,10,5,9,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186611 : Forces 13 101 12 [1,7,0,3,11,10,5,9,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step275045 : Forces 13 101 13 [1,7,0,3,0,10,5,9,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275046 : Forces 13 101 13 [1,7,12,3,0,10,5,9,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275047 : Forces 13 101 13 [1,7,0,3,12,10,5,9,11,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step275048 : Forces 13 101 13 [1,7,0,3,0,10,5,9,11,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step186612 : Forces 13 101 12 [1,7,0,3,0,10,5,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step275045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275046⟩, True.intro⟩, step275047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275049 : Forces 13 101 13 [1,7,0,3,0,10,5,9,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step275050 : Forces 13 101 13 [1,7,12,3,0,10,5,9,0,11,2,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step275051 : Forces 13 101 13 [1,7,0,3,12,10,5,9,0,11,2,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step275052 : Forces 13 101 13 [1,7,0,3,0,10,5,9,12,11,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186613 : Forces 13 101 12 [1,7,0,3,0,10,5,9,0,11,2,4] [] Required := by
  refine splitGap ?_ step275049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275050⟩, True.intro⟩, step275051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116969 : Forces 13 101 11 [1,7,0,3,0,10,5,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step186609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186610⟩, True.intro⟩, step186611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186612⟩, step186613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186614 : Forces 13 101 12 [1,7,0,3,0,0,5,9,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186615 : Forces 13 101 12 [1,7,11,3,0,0,5,9,10,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step186616 : Forces 13 101 12 [1,7,0,3,11,0,5,9,10,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step275053 : Forces 13 101 13 [1,7,0,3,0,11,5,9,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275054 : Forces 13 101 13 [1,7,12,3,0,11,5,9,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275055 : Forces 13 101 13 [1,7,0,3,12,11,5,9,10,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275056 : Forces 13 101 13 [1,7,0,3,0,11,5,9,10,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step186617 : Forces 13 101 12 [1,7,0,3,0,11,5,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step275053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275054⟩, True.intro⟩, step275055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186618 : Forces 13 101 12 [1,7,0,3,0,0,5,9,10,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116970 : Forces 13 101 11 [1,7,0,3,0,0,5,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step186614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186615⟩, True.intro⟩, step186616⟩, step186617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186619 : Forces 13 101 12 [1,7,0,3,0,0,5,9,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step186620 : Forces 13 101 12 [1,7,11,3,0,0,5,9,0,10,2,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186621 : Forces 13 101 12 [1,7,0,3,11,0,5,9,0,10,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step186622 : Forces 13 101 12 [1,7,0,3,0,11,5,9,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step186623 : Forces 13 101 12 [1,7,0,3,0,0,5,9,11,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116971 : Forces 13 101 11 [1,7,0,3,0,0,5,9,0,10,2,4] [] Required := by
  refine splitGap ?_ step186619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186620⟩, True.intro⟩, step186621⟩, step186622⟩, True.intro⟩, True.intro⟩, step186623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63268 : Forces 13 101 10 [1,7,0,3,0,0,5,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step116966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116967⟩, True.intro⟩, step116968⟩, step116969⟩, True.intro⟩, True.intro⟩, step116970⟩, step116971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116972 : Forces 13 101 11 [1,7,0,3,0,0,5,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116973 : Forces 13 101 11 [1,7,10,3,0,0,5,0,9,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x64b52499283913c62902946),(1,p 0x325a924c941c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step116974 : Forces 13 101 11 [1,7,0,3,10,0,5,0,9,0,2,4] [] Required := by
  refine priced 50 [(2,p 0x19314932620e4c8314418834518828c2),(1,p 0x1931492e4a0e44731439882c518828c2),(3,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step186624 : Forces 13 101 12 [1,7,0,3,0,10,5,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step186625 : Forces 13 101 12 [1,7,11,3,0,10,5,0,9,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c420c3c62902946),(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step186626 : Forces 13 101 12 [1,7,0,3,11,10,5,0,9,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0xc98a49931071683094144a083c618830c2),(263,p 0x3262924c941c420c2c418820c2),(790,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step275057 : Forces 13 101 13 [1,7,0,3,0,10,5,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275058 : Forces 13 101 13 [1,7,12,3,0,10,5,11,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275059 : Forces 13 101 13 [1,7,0,3,12,10,5,11,9,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step275060 : Forces 13 101 13 [1,7,0,3,0,10,5,11,9,12,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186627 : Forces 13 101 12 [1,7,0,3,0,10,5,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275058⟩, True.intro⟩, step275059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186628 : Forces 13 101 12 [1,7,0,3,0,10,5,0,9,11,2,4] [] Required := by
  refine priced 10001 [(526,p 0x2e4a0e21061e39482c418820c2),(527,p 0x2e4a0e21061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step116975 : Forces 13 101 11 [1,7,0,3,0,10,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step186624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186625⟩, True.intro⟩, step186626⟩, True.intro⟩, True.intro⟩, step186627⟩, True.intro⟩, step186628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186629 : Forces 13 101 12 [1,7,0,3,0,0,5,10,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186630 : Forces 13 101 12 [1,7,11,3,0,0,5,10,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step186631 : Forces 13 101 12 [1,7,0,3,11,0,5,10,9,0,2,4] [] Required := by
  refine priced 10003 [(175,p 0xc98a48c520628e4c8314418834518828c2),(351,p 0xc98a48c5205a8e4c8314418834518828c2),(176,p 0xc98a48c5205a8e4c831441882c518828c2),(351,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step275061 : Forces 13 101 13 [1,7,0,3,0,11,5,10,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275062 : Forces 13 101 13 [1,7,12,3,0,11,5,10,9,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275063 : Forces 13 101 13 [1,7,0,3,12,11,5,10,9,0,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275064 : Forces 13 101 13 [1,7,0,3,0,11,5,10,9,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step186632 : Forces 13 101 12 [1,7,0,3,0,11,5,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step275061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275062⟩, True.intro⟩, step275063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186633 : Forces 13 101 12 [1,7,0,3,0,0,5,10,9,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116976 : Forces 13 101 11 [1,7,0,3,0,0,5,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step186629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186630⟩, True.intro⟩, step186631⟩, step186632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116977 : Forces 13 101 11 [1,7,0,3,0,0,5,0,9,10,2,4] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step63269 : Forces 13 101 10 [1,7,0,3,0,0,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116973⟩, True.intro⟩, step116974⟩, step116975⟩, True.intro⟩, step116976⟩, True.intro⟩, step116977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116978 : Forces 13 101 11 [1,7,0,3,0,0,5,0,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116979 : Forces 13 101 11 [1,7,10,3,0,0,5,0,0,9,2,4] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step116980 : Forces 13 101 11 [1,7,0,3,10,0,5,0,0,9,2,4] [] Required := by
  refine priced 10000 [(556,p 0xcae4a0e44731439882c518828c2),(555,p 0xca64a0e44731439882c418820c2),(1111,p 0x26890838631818c6),(1111,p 0x4c8420318c)] ?_
  decide +kernel

theorem step116981 : Forces 13 101 11 [1,7,0,3,0,10,5,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step116982 : Forces 13 101 11 [1,7,0,3,0,0,5,10,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step116983 : Forces 13 101 11 [1,7,0,3,0,0,5,0,10,9,2,4] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step63270 : Forces 13 101 10 [1,7,0,3,0,0,5,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step116978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116979⟩, True.intro⟩, step116980⟩, step116981⟩, True.intro⟩, step116982⟩, step116983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29705 : Forces 13 101 9 [1,7,0,3,0,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63265⟩, True.intro⟩, step63266⟩, step63267⟩, True.intro⟩, step63268⟩, step63269⟩, step63270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13670 : Forces 13 101 8 [1,7,0,3,0,0,5,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29705
  decide +kernel

theorem step13671 : Forces 13 101 8 [1,0,7,3,0,0,5,0,0,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0x65964b41c9a241481ca3162882),(263,p 0x6594c941c89e314814a3122082),(790,p 0x6574c941c89e294814a3122082),(263,p 0x32ba64a0e44f14a4122082)] ?_
  decide +kernel

theorem step13672 : Forces 13 101 8 [1,0,0,3,7,0,5,0,0,0,2,4] [] Required := by
  refine priced 10000 [(123,p 0x65964b41c99062883107962882),(552,p 0x65964b41c89062883106962882),(61,p 0x6594c941c88e62873105962882),(368,p 0x6594c841c88e62873105922082),(246,p 0x25290a1082)] ?_
  decide +kernel

end Pure13L101
