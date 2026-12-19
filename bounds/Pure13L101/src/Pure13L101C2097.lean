import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9496 : Forces 13 101 7 [2,0,0,1,0,5,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step98417 : Forces 13 101 10 [2,6,0,1,0,5,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98418 : Forces 13 101 10 [2,6,9,1,0,5,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step98419 : Forces 13 101 10 [2,6,0,1,9,5,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step164367 : Forces 13 101 11 [2,6,0,1,0,5,9,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164368 : Forces 13 101 11 [2,6,10,1,0,5,9,0,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step164369 : Forces 13 101 11 [2,6,0,1,10,5,9,0,0,0,4,3] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251419 : Forces 13 101 12 [2,6,0,1,0,5,9,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251420 : Forces 13 101 12 [2,6,11,1,0,5,9,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step251421 : Forces 13 101 12 [2,6,0,1,11,5,9,10,0,0,4,3] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251422 : Forces 13 101 12 [2,6,0,1,0,5,9,10,11,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step347960 : Forces 13 101 13 [2,6,0,1,0,5,9,10,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347961 : Forces 13 101 13 [2,6,12,1,0,5,9,10,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step347962 : Forces 13 101 13 [2,6,0,1,12,5,9,10,0,11,4,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step347963 : Forces 13 101 13 [2,6,0,1,0,5,9,10,12,11,4,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step251423 : Forces 13 101 12 [2,6,0,1,0,5,9,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step347960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347961⟩, True.intro⟩, step347962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164370 : Forces 13 101 11 [2,6,0,1,0,5,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step251419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251420⟩, True.intro⟩, step251421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251422⟩, step251423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164371 : Forces 13 101 11 [2,6,0,1,0,5,9,0,10,0,4,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step164372 : Forces 13 101 11 [2,6,0,1,0,5,9,0,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step98420 : Forces 13 101 10 [2,6,0,1,0,5,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step164367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164368⟩, True.intro⟩, step164369⟩, True.intro⟩, True.intro⟩, step164370⟩, step164371⟩, step164372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164373 : Forces 13 101 11 [2,6,0,1,0,5,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164374 : Forces 13 101 11 [2,6,10,1,0,5,0,9,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164375 : Forces 13 101 11 [2,6,0,1,10,5,0,9,0,0,4,3] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251424 : Forces 13 101 12 [2,6,0,1,0,5,10,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251425 : Forces 13 101 12 [2,6,11,1,0,5,10,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step251426 : Forces 13 101 12 [2,6,0,1,11,5,10,9,0,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251427 : Forces 13 101 12 [2,6,0,1,0,5,10,9,11,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251428 : Forces 13 101 12 [2,6,0,1,0,5,10,9,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step164376 : Forces 13 101 11 [2,6,0,1,0,5,10,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step251424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251425⟩, True.intro⟩, step251426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251427⟩, step251428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251429 : Forces 13 101 12 [2,6,0,1,0,5,0,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251430 : Forces 13 101 12 [2,6,11,1,0,5,0,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step251431 : Forces 13 101 12 [2,6,0,1,11,5,0,9,10,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251432 : Forces 13 101 12 [2,6,0,1,0,5,11,9,10,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251433 : Forces 13 101 12 [2,6,0,1,0,5,0,9,10,11,4,3] [] Required := by
  refine priced 10001 [(417,p 0x1324e61e394834518828c2),(833,p 0x1324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164377 : Forces 13 101 11 [2,6,0,1,0,5,0,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step251429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251430⟩, True.intro⟩, step251431⟩, True.intro⟩, step251432⟩, True.intro⟩, True.intro⟩, step251433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251434 : Forces 13 101 12 [2,6,0,1,0,5,0,9,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251435 : Forces 13 101 12 [2,6,11,1,0,5,0,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step251436 : Forces 13 101 12 [2,6,0,1,11,5,0,9,0,10,4,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step347964 : Forces 13 101 13 [2,6,0,1,0,5,11,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347965 : Forces 13 101 13 [2,6,12,1,0,5,11,9,0,10,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step347966 : Forces 13 101 13 [2,6,0,1,12,5,11,9,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step347967 : Forces 13 101 13 [2,6,0,1,0,5,11,9,12,10,4,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step251437 : Forces 13 101 12 [2,6,0,1,0,5,11,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step347964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347965⟩, True.intro⟩, step347966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251438 : Forces 13 101 12 [2,6,0,1,0,5,0,9,11,10,4,3] [] Required := by
  refine priced 10001 [(417,p 0x1324e61e394834518828c2),(833,p 0x1324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164378 : Forces 13 101 11 [2,6,0,1,0,5,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step251434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251435⟩, True.intro⟩, step251436⟩, True.intro⟩, step251437⟩, True.intro⟩, step251438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98421 : Forces 13 101 10 [2,6,0,1,0,5,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step164373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164374⟩, True.intro⟩, step164375⟩, True.intro⟩, step164376⟩, True.intro⟩, step164377⟩, step164378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98422 : Forces 13 101 10 [2,6,0,1,0,5,0,0,9,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629265324e61e394834518820c2),(1,p 0x32629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164379 : Forces 13 101 11 [2,6,0,1,0,5,0,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164380 : Forces 13 101 11 [2,6,10,1,0,5,0,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step164381 : Forces 13 101 11 [2,6,0,1,10,5,0,0,0,9,4,3] [] Required := by
  refine collision 3 6 9 12 16 ?_
  decide +kernel

theorem step164382 : Forces 13 101 11 [2,6,0,1,0,5,10,0,0,9,4,3] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xca6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step251439 : Forces 13 101 12 [2,6,0,1,0,5,0,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251440 : Forces 13 101 12 [2,6,11,1,0,5,0,10,0,9,4,3] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0992731118a40c51862883142),(667,p 0xa92941120e61a2948),(667,p 0x2a4a50447398314a),(1333,p 0x264a503c7398314a)] ?_
  decide +kernel

theorem step251441 : Forces 13 101 12 [2,6,0,1,11,5,0,10,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step251442 : Forces 13 101 12 [2,6,0,1,0,5,11,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step251443 : Forces 13 101 12 [2,6,0,1,0,5,0,10,11,9,4,3] [] Required := by
  refine priced 10001 [(417,p 0x1324e61e394834518828c2),(833,p 0x1324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164383 : Forces 13 101 11 [2,6,0,1,0,5,0,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step251439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251440⟩, True.intro⟩, step251441⟩, True.intro⟩, step251442⟩, True.intro⟩, step251443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164384 : Forces 13 101 11 [2,6,0,1,0,5,0,0,10,9,4,3] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98423 : Forces 13 101 10 [2,6,0,1,0,5,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step164379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164380⟩, True.intro⟩, step164381⟩, True.intro⟩, step164382⟩, step164383⟩, step164384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48132 : Forces 13 101 9 [2,6,0,1,0,5,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step98417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98418⟩, True.intro⟩, step98419⟩, True.intro⟩, step98420⟩, step98421⟩, step98422⟩, step98423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21033 : Forces 13 101 8 [2,6,0,1,0,5,0,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48132
  decide +kernel

theorem step9497 : Forces 13 101 7 [2,6,0,1,0,5,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21033
  decide +kernel

theorem step9498 : Forces 13 101 7 [2,0,6,1,0,5,0,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9499 : Forces 13 101 7 [2,0,0,1,6,5,0,0,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9500 : Forces 13 101 7 [2,0,0,1,0,5,6,0,0,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x65964a41c4a0c4482905922082),(465,p 0x65954941c420c3c72904922082),(697,p 0x6574c941c420c3c72904922082),(233,p 0x6554c841c420c3462904922082)] ?_
  decide +kernel

theorem step9501 : Forces 13 101 7 [2,0,0,1,0,5,0,6,0,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x65931282a49cc4482906962082),(666,p 0x65725282241cc3462904922082),(1334,p 0x1084)] ?_
  decide +kernel

theorem step9502 : Forces 13 101 7 [2,0,0,1,0,5,0,0,6,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step9503 : Forces 13 101 7 [2,0,0,1,0,5,0,0,0,6,4,3] [] Required := by
  refine priced 20 [(1,p 0x32ba641cc3c72905922082),(1,p 0x32aa241cc3c72905922082),(1,p 0x32aa241cc3c72904922082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step3677 : Forces 13 101 6 [2,0,0,1,0,5,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9497⟩, step9498⟩, True.intro⟩, step9499⟩, True.intro⟩, step9500⟩, step9501⟩, step9502⟩, step9503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9504 : Forces 13 101 7 [2,0,0,1,0,0,5,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step98424 : Forces 13 101 10 [2,6,0,1,0,0,5,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98425 : Forces 13 101 10 [2,6,9,1,0,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step98426 : Forces 13 101 10 [2,6,0,1,9,0,5,0,0,0,4,3] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(741,p 0x32caa4a0e44831439882c518828c2),(370,p 0x154c8420318c)] ?_
  decide +kernel

theorem step164385 : Forces 13 101 11 [2,6,0,1,0,9,5,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164386 : Forces 13 101 11 [2,6,10,1,0,9,5,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step164387 : Forces 13 101 11 [2,6,0,1,10,9,5,0,0,0,4,3] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251444 : Forces 13 101 12 [2,6,0,1,0,9,5,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251445 : Forces 13 101 12 [2,6,11,1,0,9,5,10,0,0,4,3] [] Required := by
  refine priced 8 [(2,p 0xca64a5025271a2948),(1,p 0x154c94a0294a)] ?_
  decide +kernel

theorem step251446 : Forces 13 101 12 [2,6,0,1,11,9,5,10,0,0,4,3] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251447 : Forces 13 101 12 [2,6,0,1,0,9,5,10,11,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step251448 : Forces 13 101 12 [2,6,0,1,0,9,5,10,0,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164388 : Forces 13 101 11 [2,6,0,1,0,9,5,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step251444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251445⟩, True.intro⟩, step251446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251447⟩, step251448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164389 : Forces 13 101 11 [2,6,0,1,0,9,5,0,10,0,4,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step164390 : Forces 13 101 11 [2,6,0,1,0,9,5,0,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step98427 : Forces 13 101 10 [2,6,0,1,0,9,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step164385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164386⟩, True.intro⟩, step164387⟩, True.intro⟩, True.intro⟩, step164388⟩, step164389⟩, step164390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164391 : Forces 13 101 11 [2,6,0,1,0,0,5,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164392 : Forces 13 101 11 [2,6,10,1,0,0,5,9,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step164393 : Forces 13 101 11 [2,6,0,1,10,0,5,9,0,0,4,3] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step251449 : Forces 13 101 12 [2,6,0,1,0,10,5,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251450 : Forces 13 101 12 [2,6,11,1,0,10,5,9,0,0,4,3] [] Required := by
  refine priced 8 [(2,p 0xca64a5025271a2948),(1,p 0x154c94a0294a)] ?_
  decide +kernel

theorem step251451 : Forces 13 101 12 [2,6,0,1,11,10,5,9,0,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251452 : Forces 13 101 12 [2,6,0,1,0,10,5,9,11,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251453 : Forces 13 101 12 [2,6,0,1,0,10,5,9,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step164394 : Forces 13 101 11 [2,6,0,1,0,10,5,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step251449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251450⟩, True.intro⟩, step251451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251452⟩, step251453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251454 : Forces 13 101 12 [2,6,0,1,0,0,5,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251455 : Forces 13 101 12 [2,6,11,1,0,0,5,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step251456 : Forces 13 101 12 [2,6,0,1,11,0,5,9,10,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251457 : Forces 13 101 12 [2,6,0,1,0,11,5,9,10,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251458 : Forces 13 101 12 [2,6,0,1,0,0,5,9,10,11,4,3] [] Required := by
  refine priced 9999 [(370,p 0x9a641482c518828c2),(247,p 0x9a239482c518828c2),(741,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step164395 : Forces 13 101 11 [2,6,0,1,0,0,5,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step251454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251455⟩, True.intro⟩, step251456⟩, step251457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164396 : Forces 13 101 11 [2,6,0,1,0,0,5,9,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step98428 : Forces 13 101 10 [2,6,0,1,0,0,5,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step164391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164392⟩, True.intro⟩, step164393⟩, step164394⟩, True.intro⟩, True.intro⟩, step164395⟩, step164396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98429 : Forces 13 101 10 [2,6,0,1,0,0,5,0,9,0,4,3] [] Required := by
  refine priced 10001 [(417,p 0x32629264a41c99e39482c518828c2),(208,p 0x32629254941c99e39482c518828c2),(625,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step164397 : Forces 13 101 11 [2,6,0,1,0,0,5,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164398 : Forces 13 101 11 [2,6,10,1,0,0,5,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step164399 : Forces 13 101 11 [2,6,0,1,10,0,5,0,0,9,4,3] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step164400 : Forces 13 101 11 [2,6,0,1,0,10,5,0,0,9,4,3] [] Required := by
  refine priced 7 [(1,p 0xcaa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step251459 : Forces 13 101 12 [2,6,0,1,0,0,5,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251460 : Forces 13 101 12 [2,6,11,1,0,0,5,10,0,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x1925281293913c52902946),(1,p 0x1525281293913c52902946)] ?_
  decide +kernel

theorem step251461 : Forces 13 101 12 [2,6,0,1,11,0,5,10,0,9,4,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step251462 : Forces 13 101 12 [2,6,0,1,0,11,5,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step251463 : Forces 13 101 12 [2,6,0,1,0,0,5,10,11,9,4,3] [] Required := by
  refine priced 9999 [(370,p 0x9a641482c518828c2),(247,p 0x9a239482c518828c2),(741,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step164401 : Forces 13 101 11 [2,6,0,1,0,0,5,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step251459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251460⟩, True.intro⟩, step251461⟩, step251462⟩, True.intro⟩, True.intro⟩, step251463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164402 : Forces 13 101 11 [2,6,0,1,0,0,5,0,10,9,4,3] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98430 : Forces 13 101 10 [2,6,0,1,0,0,5,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step164397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164398⟩, True.intro⟩, step164399⟩, step164400⟩, True.intro⟩, step164401⟩, step164402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48133 : Forces 13 101 9 [2,6,0,1,0,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step98424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98425⟩, True.intro⟩, step98426⟩, step98427⟩, True.intro⟩, step98428⟩, step98429⟩, step98430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21034 : Forces 13 101 8 [2,6,0,1,0,0,5,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48133
  decide +kernel

theorem step9505 : Forces 13 101 7 [2,6,0,1,0,0,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21034
  decide +kernel

theorem step9506 : Forces 13 101 7 [2,0,6,1,0,0,5,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9507 : Forces 13 101 7 [2,0,0,1,6,0,5,0,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9508 : Forces 13 101 7 [2,0,0,1,0,6,5,0,0,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x65964a41c4a0c4482905922082),(465,p 0x65954941c420c3c72904922082),(697,p 0x6574c941c420c3c72904922082),(233,p 0x6554c841c420c3462904922082)] ?_
  decide +kernel

theorem step9509 : Forces 13 101 7 [2,0,0,1,0,0,5,6,0,0,4,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281893934482907962882),(666,p 0x3299294112c529048e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step9510 : Forces 13 101 7 [2,0,0,1,0,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(250,p 0x64c524c9883933c72905962882),(583,p 0x64c524a9283933c72905962882),(417,p 0x64c524a9283933c72904922082)] ?_
  decide +kernel

theorem step9511 : Forces 13 101 7 [2,0,0,1,0,0,5,0,0,6,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x32a9283913c72905922082),(714,p 0x1121070a1082)] ?_
  decide +kernel

theorem step3678 : Forces 13 101 6 [2,0,0,1,0,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9505⟩, step9506⟩, True.intro⟩, step9507⟩, step9508⟩, True.intro⟩, step9509⟩, step9510⟩, step9511⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
