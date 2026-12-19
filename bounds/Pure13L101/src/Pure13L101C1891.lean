import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45984 : Forces 13 101 9 [3,1,0,5,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45985 : Forces 13 101 9 [3,1,8,5,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step94298 : Forces 13 101 10 [3,1,0,5,8,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step94299 : Forces 13 101 10 [3,1,9,5,8,0,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step94300 : Forces 13 101 10 [3,1,0,5,8,9,7,0,0,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step94301 : Forces 13 101 10 [3,1,0,5,8,0,7,9,0,6,0,2] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step94302 : Forces 13 101 10 [3,1,0,5,8,0,7,0,9,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d4316932520e4c831441882c518828c2),(714,p 0x3262d431692a4a0e44731439882c518820c2),(239,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158485 : Forces 13 101 11 [3,1,0,5,8,0,7,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158486 : Forces 13 101 11 [3,1,10,5,8,0,7,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158487 : Forces 13 101 11 [3,1,0,5,8,10,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step158488 : Forces 13 101 11 [3,1,0,5,8,0,7,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158489 : Forces 13 101 11 [3,1,0,5,8,0,7,0,10,6,9,2] [] Required := by
  refine priced 10000 [(278,p 0x325a0e4c831439882c518828c2),(833,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] ?_
  decide +kernel

theorem step94303 : Forces 13 101 10 [3,1,0,5,8,0,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step158485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158486⟩, True.intro⟩, True.intro⟩, step158487⟩, True.intro⟩, step158488⟩, step158489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45986 : Forces 13 101 9 [3,1,0,5,8,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step94298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94299⟩, True.intro⟩, True.intro⟩, step94300⟩, True.intro⟩, step94301⟩, step94302⟩, True.intro⟩, step94303⟩, True.intro⟩
  decide +kernel

theorem step94304 : Forces 13 101 10 [3,1,0,5,0,8,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94305 : Forces 13 101 10 [3,1,9,5,0,8,7,0,0,6,0,2] [] Required := by
  refine collision 1 4 5 7 15 ?_
  decide +kernel

theorem step94306 : Forces 13 101 10 [3,1,0,5,9,8,7,0,0,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step158490 : Forces 13 101 11 [3,1,0,5,0,8,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158491 : Forces 13 101 11 [3,1,10,5,0,8,7,9,0,6,0,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step158492 : Forces 13 101 11 [3,1,0,5,10,8,7,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158493 : Forces 13 101 11 [3,1,0,5,0,8,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step158494 : Forces 13 101 11 [3,1,0,5,0,8,7,9,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step94307 : Forces 13 101 10 [3,1,0,5,0,8,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step158490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158491⟩, True.intro⟩, step158492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158493⟩, True.intro⟩, step158494⟩, True.intro⟩
  decide +kernel

theorem step94308 : Forces 13 101 10 [3,1,0,5,0,8,7,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94309 : Forces 13 101 10 [3,1,0,5,0,8,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45987 : Forces 13 101 9 [3,1,0,5,0,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step94304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94305⟩, True.intro⟩, step94306⟩, True.intro⟩, True.intro⟩, step94307⟩, step94308⟩, True.intro⟩, step94309⟩, True.intro⟩
  decide +kernel

theorem step94310 : Forces 13 101 10 [3,1,0,5,0,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94311 : Forces 13 101 10 [3,1,9,5,0,0,7,8,0,6,0,2] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step94312 : Forces 13 101 10 [3,1,0,5,9,0,7,8,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step158495 : Forces 13 101 11 [3,1,0,5,0,9,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158496 : Forces 13 101 11 [3,1,10,5,0,9,7,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158497 : Forces 13 101 11 [3,1,0,5,10,9,7,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158498 : Forces 13 101 11 [3,1,0,5,0,9,7,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step158499 : Forces 13 101 11 [3,1,0,5,0,9,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step94313 : Forces 13 101 10 [3,1,0,5,0,9,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step158495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158496⟩, True.intro⟩, step158497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158498⟩, True.intro⟩, step158499⟩, True.intro⟩
  decide +kernel

theorem step94314 : Forces 13 101 10 [3,1,0,5,0,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step94315 : Forces 13 101 10 [3,1,0,5,0,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step45988 : Forces 13 101 9 [3,1,0,5,0,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step94310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94311⟩, True.intro⟩, step94312⟩, step94313⟩, True.intro⟩, True.intro⟩, step94314⟩, True.intro⟩, step94315⟩, True.intro⟩
  decide +kernel

theorem step45989 : Forces 13 101 9 [3,1,0,5,0,0,7,0,8,6,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step94316 : Forces 13 101 10 [3,1,0,5,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94317 : Forces 13 101 10 [3,1,9,5,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94318 : Forces 13 101 10 [3,1,0,5,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step94319 : Forces 13 101 10 [3,1,0,5,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step94320 : Forces 13 101 10 [3,1,0,5,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step94321 : Forces 13 101 10 [3,1,0,5,0,0,7,0,9,6,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45990 : Forces 13 101 9 [3,1,0,5,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step94316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94317⟩, True.intro⟩, step94318⟩, step94319⟩, True.intro⟩, step94320⟩, step94321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20231 : Forces 13 101 8 [3,1,0,5,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step45984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45985⟩, True.intro⟩, step45986⟩, step45987⟩, True.intro⟩, step45988⟩, step45989⟩, True.intro⟩, step45990⟩, True.intro⟩
  decide +kernel

theorem step45991 : Forces 13 101 9 [3,1,0,5,0,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45992 : Forces 13 101 9 [3,1,8,5,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step45993 : Forces 13 101 9 [3,1,0,5,8,0,0,7,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94322 : Forces 13 101 10 [3,1,0,5,0,8,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94323 : Forces 13 101 10 [3,1,9,5,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step94324 : Forces 13 101 10 [3,1,0,5,9,8,0,7,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step158500 : Forces 13 101 11 [3,1,0,5,0,8,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158501 : Forces 13 101 11 [3,1,10,5,0,8,9,7,0,6,0,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step158502 : Forces 13 101 11 [3,1,0,5,10,8,9,7,0,6,0,2] [] Required := by
  refine priced 21 [(1,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step158503 : Forces 13 101 11 [3,1,0,5,0,8,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step158504 : Forces 13 101 11 [3,1,0,5,0,8,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step94325 : Forces 13 101 10 [3,1,0,5,0,8,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step158500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158501⟩, True.intro⟩, step158502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158503⟩, True.intro⟩, step158504⟩, True.intro⟩
  decide +kernel

theorem step94326 : Forces 13 101 10 [3,1,0,5,0,8,0,7,9,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158505 : Forces 13 101 11 [3,1,0,5,0,8,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158506 : Forces 13 101 11 [3,1,10,5,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158507 : Forces 13 101 11 [3,1,0,5,10,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158508 : Forces 13 101 11 [3,1,0,5,0,8,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158509 : Forces 13 101 11 [3,1,0,5,0,8,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step94327 : Forces 13 101 10 [3,1,0,5,0,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step158505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158506⟩, True.intro⟩, step158507⟩, True.intro⟩, step158508⟩, True.intro⟩, step158509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45994 : Forces 13 101 9 [3,1,0,5,0,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step94322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94323⟩, True.intro⟩, step94324⟩, True.intro⟩, step94325⟩, True.intro⟩, step94326⟩, True.intro⟩, step94327⟩, True.intro⟩
  decide +kernel

theorem step94328 : Forces 13 101 10 [3,1,0,5,0,0,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94329 : Forces 13 101 10 [3,1,9,5,0,0,8,7,0,6,0,2] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step94330 : Forces 13 101 10 [3,1,0,5,9,0,8,7,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step158510 : Forces 13 101 11 [3,1,0,5,0,9,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158511 : Forces 13 101 11 [3,1,10,5,0,9,8,7,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158512 : Forces 13 101 11 [3,1,0,5,10,9,8,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158513 : Forces 13 101 11 [3,1,0,5,0,9,8,7,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step242005 : Forces 13 101 12 [3,1,0,5,0,9,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step242006 : Forces 13 101 12 [3,1,11,5,0,9,8,7,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step242007 : Forces 13 101 12 [3,1,0,5,11,9,8,7,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242008 : Forces 13 101 12 [3,1,0,5,0,9,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step158514 : Forces 13 101 11 [3,1,0,5,0,9,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step242005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242006⟩, True.intro⟩, step242007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94331 : Forces 13 101 10 [3,1,0,5,0,9,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step158510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158511⟩, True.intro⟩, step158512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158513⟩, True.intro⟩, step158514⟩, True.intro⟩
  decide +kernel

theorem step94332 : Forces 13 101 10 [3,1,0,5,0,0,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step94333 : Forces 13 101 10 [3,1,0,5,0,0,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step45995 : Forces 13 101 9 [3,1,0,5,0,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step94328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94329⟩, True.intro⟩, step94330⟩, step94331⟩, True.intro⟩, True.intro⟩, step94332⟩, True.intro⟩, step94333⟩, True.intro⟩
  decide +kernel

theorem step45996 : Forces 13 101 9 [3,1,0,5,0,0,0,7,8,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step94334 : Forces 13 101 10 [3,1,0,5,0,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step94335 : Forces 13 101 10 [3,1,9,5,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94336 : Forces 13 101 10 [3,1,0,5,9,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step242009 : Forces 13 101 12 [3,1,0,5,0,9,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242010 : Forces 13 101 12 [3,1,11,5,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step242011 : Forces 13 101 12 [3,1,0,5,11,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step337537 : Forces 13 101 13 [3,1,0,5,0,9,11,7,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337538 : Forces 13 101 13 [3,1,12,5,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step397683 : Forces 13 101 14 [3,1,0,5,12,9,11,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397684 : Forces 13 101 14 [3,1,13,5,12,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397685 : Forces 13 101 14 [3,1,0,5,12,9,11,7,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step337539 : Forces 13 101 13 [3,1,0,5,12,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step397683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337540 : Forces 13 101 13 [3,1,0,5,0,9,11,7,12,6,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242012 : Forces 13 101 12 [3,1,0,5,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step337537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337538⟩, True.intro⟩, step337539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242013 : Forces 13 101 12 [3,1,0,5,0,9,0,7,11,6,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158515 : Forces 13 101 11 [3,1,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step242009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242010⟩, True.intro⟩, step242011⟩, True.intro⟩, step242012⟩, True.intro⟩, step242013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94337 : Forces 13 101 10 [3,1,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step158515
  decide +kernel

theorem step94338 : Forces 13 101 10 [3,1,0,5,0,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step94339 : Forces 13 101 10 [3,1,0,5,0,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step45997 : Forces 13 101 9 [3,1,0,5,0,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step94334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94335⟩, True.intro⟩, step94336⟩, step94337⟩, step94338⟩, True.intro⟩, step94339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20232 : Forces 13 101 8 [3,1,0,5,0,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step45991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45992⟩, True.intro⟩, step45993⟩, step45994⟩, step45995⟩, True.intro⟩, step45996⟩, True.intro⟩, step45997⟩, True.intro⟩
  decide +kernel

theorem step20233 : Forces 13 101 8 [3,1,0,5,0,0,0,0,7,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0xc98b50c5a4caa89e39482c518828c2),(238,p 0xc98b50c5a4caa89e394824418820c2),(715,p 0xc98b50c5a4aa679e394824418820c2)] ?_
  decide +kernel

theorem step45998 : Forces 13 101 9 [3,1,0,5,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step45999 : Forces 13 101 9 [3,1,8,5,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step46000 : Forces 13 101 9 [3,1,0,5,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step158516 : Forces 13 101 11 [3,1,0,5,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158517 : Forces 13 101 11 [3,1,10,5,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158518 : Forces 13 101 11 [3,1,0,5,10,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step242014 : Forces 13 101 12 [3,1,0,5,0,8,10,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step242015 : Forces 13 101 12 [3,1,11,5,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step337541 : Forces 13 101 13 [3,1,0,5,11,8,10,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step337542 : Forces 13 101 13 [3,1,12,5,11,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429721 : Forces 13 101 15 [3,1,0,5,11,8,10,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429722 : Forces 13 101 15 [3,1,14,5,11,8,10,12,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429723 : Forces 13 101 15 [3,1,0,5,11,8,10,12,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step397686 : Forces 13 101 14 [3,1,0,5,11,8,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step429721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337543 : Forces 13 101 13 [3,1,0,5,11,8,10,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397686
  decide +kernel

theorem step337544 : Forces 13 101 13 [3,1,0,5,11,8,10,0,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242016 : Forces 13 101 12 [3,1,0,5,11,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step337541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337543⟩, step337544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337545 : Forces 13 101 13 [3,1,0,5,0,8,10,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337546 : Forces 13 101 13 [3,1,12,5,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429724 : Forces 13 101 15 [3,1,0,5,12,8,10,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429725 : Forces 13 101 15 [3,1,14,5,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429726 : Forces 13 101 15 [3,1,0,5,12,8,10,11,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397687 : Forces 13 101 14 [3,1,0,5,12,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step429724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337547 : Forces 13 101 13 [3,1,0,5,12,8,10,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397687
  decide +kernel

theorem step337548 : Forces 13 101 13 [3,1,0,5,0,8,10,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242017 : Forces 13 101 12 [3,1,0,5,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step337545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337546⟩, True.intro⟩, step337547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242018 : Forces 13 101 12 [3,1,0,5,0,8,10,0,11,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step158519 : Forces 13 101 11 [3,1,0,5,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step242014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242015⟩, True.intro⟩, step242016⟩, True.intro⟩, True.intro⟩, step242017⟩, step242018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242019 : Forces 13 101 12 [3,1,0,5,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242020 : Forces 13 101 12 [3,1,11,5,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step337549 : Forces 13 101 13 [3,1,0,5,11,8,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337550 : Forces 13 101 13 [3,1,12,5,11,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429727 : Forces 13 101 15 [3,1,0,5,11,8,12,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429728 : Forces 13 101 15 [3,1,14,5,11,8,12,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429729 : Forces 13 101 15 [3,1,0,5,11,8,12,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step397688 : Forces 13 101 14 [3,1,0,5,11,8,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step429727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337551 : Forces 13 101 13 [3,1,0,5,11,8,12,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397688
  decide +kernel

theorem step429730 : Forces 13 101 15 [3,1,0,5,11,8,0,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429731 : Forces 13 101 15 [3,1,14,5,11,8,0,10,12,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429732 : Forces 13 101 15 [3,1,0,5,11,8,14,10,12,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step397689 : Forces 13 101 14 [3,1,0,5,11,8,0,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step429730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337552 : Forces 13 101 13 [3,1,0,5,11,8,0,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397689
  decide +kernel

theorem step242021 : Forces 13 101 12 [3,1,0,5,11,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step337549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337551⟩, True.intro⟩, step337552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337553 : Forces 13 101 13 [3,1,0,5,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337554 : Forces 13 101 13 [3,1,12,5,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429733 : Forces 13 101 15 [3,1,0,5,12,8,11,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429734 : Forces 13 101 15 [3,1,14,5,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429735 : Forces 13 101 15 [3,1,0,5,12,8,11,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397690 : Forces 13 101 14 [3,1,0,5,12,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step429733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337555 : Forces 13 101 13 [3,1,0,5,12,8,11,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397690
  decide +kernel

theorem step337556 : Forces 13 101 13 [3,1,0,5,0,8,11,10,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step242022 : Forces 13 101 12 [3,1,0,5,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step337553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337554⟩, True.intro⟩, step337555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242023 : Forces 13 101 12 [3,1,0,5,0,8,0,10,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158520 : Forces 13 101 11 [3,1,0,5,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step242019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242020⟩, True.intro⟩, step242021⟩, True.intro⟩, step242022⟩, True.intro⟩, step242023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158521 : Forces 13 101 11 [3,1,0,5,0,8,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step94340 : Forces 13 101 10 [3,1,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step158516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158517⟩, True.intro⟩, step158518⟩, True.intro⟩, step158519⟩, step158520⟩, step158521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46001 : Forces 13 101 9 [3,1,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step94340
  decide +kernel

theorem step158522 : Forces 13 101 11 [3,1,0,5,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158523 : Forces 13 101 11 [3,1,10,5,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158524 : Forces 13 101 11 [3,1,0,5,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step242024 : Forces 13 101 12 [3,1,0,5,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step242025 : Forces 13 101 12 [3,1,11,5,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step337557 : Forces 13 101 13 [3,1,0,5,11,10,8,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step337558 : Forces 13 101 13 [3,1,12,5,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429736 : Forces 13 101 15 [3,1,0,5,11,10,8,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429737 : Forces 13 101 15 [3,1,14,5,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429738 : Forces 13 101 15 [3,1,0,5,11,10,8,12,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step397691 : Forces 13 101 14 [3,1,0,5,11,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step429736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337559 : Forces 13 101 13 [3,1,0,5,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397691
  decide +kernel

theorem step337560 : Forces 13 101 13 [3,1,0,5,11,10,8,0,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242026 : Forces 13 101 12 [3,1,0,5,11,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step337557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337559⟩, step337560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337561 : Forces 13 101 13 [3,1,0,5,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337562 : Forces 13 101 13 [3,1,12,5,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429739 : Forces 13 101 15 [3,1,0,5,12,10,8,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429740 : Forces 13 101 15 [3,1,14,5,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429741 : Forces 13 101 15 [3,1,0,5,12,10,8,11,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397692 : Forces 13 101 14 [3,1,0,5,12,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step429739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337563 : Forces 13 101 13 [3,1,0,5,12,10,8,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397692
  decide +kernel

theorem step337564 : Forces 13 101 13 [3,1,0,5,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242027 : Forces 13 101 12 [3,1,0,5,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step337561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337562⟩, True.intro⟩, step337563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337565 : Forces 13 101 13 [3,1,0,5,0,10,8,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337566 : Forces 13 101 13 [3,1,12,5,0,10,8,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step337567 : Forces 13 101 13 [3,1,0,5,12,10,8,0,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step337568 : Forces 13 101 13 [3,1,0,5,0,10,8,12,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step242028 : Forces 13 101 12 [3,1,0,5,0,10,8,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step337565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337566⟩, True.intro⟩, step337567⟩, True.intro⟩, True.intro⟩, step337568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158525 : Forces 13 101 11 [3,1,0,5,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step242024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242025⟩, True.intro⟩, step242026⟩, True.intro⟩, True.intro⟩, step242027⟩, step242028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242029 : Forces 13 101 12 [3,1,0,5,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step242030 : Forces 13 101 12 [3,1,11,5,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step337569 : Forces 13 101 13 [3,1,0,5,11,0,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337570 : Forces 13 101 13 [3,1,12,5,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429742 : Forces 13 101 15 [3,1,0,5,11,12,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429743 : Forces 13 101 15 [3,1,14,5,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429744 : Forces 13 101 15 [3,1,0,5,11,12,8,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step397693 : Forces 13 101 14 [3,1,0,5,11,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step429742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337571 : Forces 13 101 13 [3,1,0,5,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397693
  decide +kernel

theorem step337572 : Forces 13 101 13 [3,1,0,5,11,0,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242031 : Forces 13 101 12 [3,1,0,5,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step337569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337570⟩, True.intro⟩, True.intro⟩, step337571⟩, True.intro⟩, True.intro⟩, step337572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337573 : Forces 13 101 13 [3,1,0,5,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337574 : Forces 13 101 13 [3,1,12,5,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429745 : Forces 13 101 15 [3,1,0,5,12,11,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429746 : Forces 13 101 15 [3,1,14,5,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429747 : Forces 13 101 15 [3,1,0,5,12,11,8,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397694 : Forces 13 101 14 [3,1,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step429745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337575 : Forces 13 101 13 [3,1,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397694
  decide +kernel

theorem step337576 : Forces 13 101 13 [3,1,0,5,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242032 : Forces 13 101 12 [3,1,0,5,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step337573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337574⟩, True.intro⟩, step337575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242033 : Forces 13 101 12 [3,1,0,5,0,0,8,10,11,6,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step158526 : Forces 13 101 11 [3,1,0,5,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step242029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242030⟩, True.intro⟩, step242031⟩, step242032⟩, True.intro⟩, True.intro⟩, step242033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158527 : Forces 13 101 11 [3,1,0,5,0,0,8,0,10,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x54941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x84206962948)] ?_
  decide +kernel

theorem step94341 : Forces 13 101 10 [3,1,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step158522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158523⟩, True.intro⟩, step158524⟩, step158525⟩, True.intro⟩, step158526⟩, step158527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46002 : Forces 13 101 9 [3,1,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step94341
  decide +kernel

theorem step158528 : Forces 13 101 11 [3,1,0,5,0,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step158529 : Forces 13 101 11 [3,1,10,5,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158530 : Forces 13 101 11 [3,1,0,5,10,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step242034 : Forces 13 101 12 [3,1,0,5,0,10,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242035 : Forces 13 101 12 [3,1,11,5,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step337577 : Forces 13 101 13 [3,1,0,5,11,10,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337578 : Forces 13 101 13 [3,1,12,5,11,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429748 : Forces 13 101 15 [3,1,0,5,11,10,12,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429749 : Forces 13 101 15 [3,1,14,5,11,10,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429750 : Forces 13 101 15 [3,1,0,5,11,10,12,8,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step397695 : Forces 13 101 14 [3,1,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step429748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337579 : Forces 13 101 13 [3,1,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397695
  decide +kernel

theorem step337580 : Forces 13 101 13 [3,1,0,5,11,10,0,8,12,6,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step242036 : Forces 13 101 12 [3,1,0,5,11,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step337577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337579⟩, True.intro⟩, step337580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337581 : Forces 13 101 13 [3,1,0,5,0,10,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337582 : Forces 13 101 13 [3,1,12,5,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429751 : Forces 13 101 15 [3,1,0,5,12,10,11,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429752 : Forces 13 101 15 [3,1,14,5,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429753 : Forces 13 101 15 [3,1,0,5,12,10,11,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397696 : Forces 13 101 14 [3,1,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step429751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337583 : Forces 13 101 13 [3,1,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397696
  decide +kernel

theorem step337584 : Forces 13 101 13 [3,1,0,5,0,10,11,8,12,6,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x1e314824418820c2),(556,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step242037 : Forces 13 101 12 [3,1,0,5,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step337581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337582⟩, True.intro⟩, step337583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242038 : Forces 13 101 12 [3,1,0,5,0,10,0,8,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158531 : Forces 13 101 11 [3,1,0,5,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step242034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242035⟩, True.intro⟩, step242036⟩, True.intro⟩, step242037⟩, True.intro⟩, step242038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242039 : Forces 13 101 12 [3,1,0,5,0,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step242040 : Forces 13 101 12 [3,1,11,5,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step337585 : Forces 13 101 13 [3,1,0,5,11,0,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337586 : Forces 13 101 13 [3,1,12,5,11,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429754 : Forces 13 101 15 [3,1,0,5,11,12,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429755 : Forces 13 101 15 [3,1,14,5,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429756 : Forces 13 101 15 [3,1,0,5,11,12,10,8,14,6,7,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step397697 : Forces 13 101 14 [3,1,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step429754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337587 : Forces 13 101 13 [3,1,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397697
  decide +kernel

theorem step337588 : Forces 13 101 13 [3,1,0,5,11,0,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242041 : Forces 13 101 12 [3,1,0,5,11,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step337585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337586⟩, True.intro⟩, True.intro⟩, step337587⟩, True.intro⟩, True.intro⟩, step337588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337589 : Forces 13 101 13 [3,1,0,5,0,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337590 : Forces 13 101 13 [3,1,12,5,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429757 : Forces 13 101 15 [3,1,0,5,12,11,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429758 : Forces 13 101 15 [3,1,14,5,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429759 : Forces 13 101 15 [3,1,0,5,12,11,10,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397698 : Forces 13 101 14 [3,1,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step429757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337591 : Forces 13 101 13 [3,1,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step397698
  decide +kernel

theorem step337592 : Forces 13 101 13 [3,1,0,5,0,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242042 : Forces 13 101 12 [3,1,0,5,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step337589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337590⟩, True.intro⟩, step337591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242043 : Forces 13 101 12 [3,1,0,5,0,0,10,8,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step158532 : Forces 13 101 11 [3,1,0,5,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step242039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242040⟩, True.intro⟩, step242041⟩, step242042⟩, True.intro⟩, True.intro⟩, step242043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158533 : Forces 13 101 11 [3,1,0,5,0,0,0,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step94342 : Forces 13 101 10 [3,1,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step158528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158529⟩, True.intro⟩, step158530⟩, step158531⟩, step158532⟩, True.intro⟩, step158533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46003 : Forces 13 101 9 [3,1,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step94342
  decide +kernel

theorem step46004 : Forces 13 101 9 [3,1,0,5,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20234 : Forces 13 101 8 [3,1,0,5,0,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step45998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45999⟩, True.intro⟩, step46000⟩, step46001⟩, step46002⟩, step46003⟩, step46004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20235 : Forces 13 101 8 [3,1,0,5,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step20236 : Forces 13 101 8 [3,1,7,5,0,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
