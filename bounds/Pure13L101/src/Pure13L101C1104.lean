import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35206 : Forces 13 101 9 [1,5,0,3,0,0,7,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35207 : Forces 13 101 9 [1,5,8,3,0,0,7,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step74996 : Forces 13 101 10 [1,5,0,3,8,0,7,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74997 : Forces 13 101 10 [1,5,9,3,8,0,7,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step74998 : Forces 13 101 10 [1,5,0,3,8,9,7,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d46552907108308414420834518828c2),(1,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step74999 : Forces 13 101 10 [1,5,0,3,8,0,7,9,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75000 : Forces 13 101 10 [1,5,0,3,8,0,7,0,9,4,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step75001 : Forces 13 101 10 [1,5,0,3,8,0,7,0,0,4,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step35208 : Forces 13 101 9 [1,5,0,3,8,0,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step74996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74997⟩, True.intro⟩, True.intro⟩, step74998⟩, True.intro⟩, step74999⟩, step75000⟩, True.intro⟩, step75001⟩, True.intro⟩
  decide +kernel

theorem step75002 : Forces 13 101 10 [1,5,0,3,0,8,7,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step75003 : Forces 13 101 10 [1,5,9,3,0,8,7,0,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75004 : Forces 13 101 10 [1,5,0,3,9,8,7,0,0,4,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step134850 : Forces 13 101 11 [1,5,0,3,0,8,7,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134851 : Forces 13 101 11 [1,5,10,3,0,8,7,9,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step134852 : Forces 13 101 11 [1,5,0,3,10,8,7,9,0,4,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134853 : Forces 13 101 11 [1,5,0,3,0,8,7,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134854 : Forces 13 101 11 [1,5,0,3,0,8,7,9,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step75005 : Forces 13 101 10 [1,5,0,3,0,8,7,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step134850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134851⟩, True.intro⟩, step134852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134853⟩, True.intro⟩, step134854⟩, True.intro⟩
  decide +kernel

theorem step75006 : Forces 13 101 10 [1,5,0,3,0,8,7,0,9,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step75007 : Forces 13 101 10 [1,5,0,3,0,8,7,0,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step35209 : Forces 13 101 9 [1,5,0,3,0,8,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step75002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75003⟩, True.intro⟩, step75004⟩, True.intro⟩, True.intro⟩, step75005⟩, step75006⟩, True.intro⟩, step75007⟩, True.intro⟩
  decide +kernel

theorem step75008 : Forces 13 101 10 [1,5,0,3,0,0,7,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step75009 : Forces 13 101 10 [1,5,9,3,0,0,7,8,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75010 : Forces 13 101 10 [1,5,0,3,9,0,7,8,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134855 : Forces 13 101 11 [1,5,0,3,0,9,7,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134856 : Forces 13 101 11 [1,5,10,3,0,9,7,8,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step134857 : Forces 13 101 11 [1,5,0,3,10,9,7,8,0,4,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134858 : Forces 13 101 11 [1,5,0,3,0,9,7,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134859 : Forces 13 101 11 [1,5,0,3,0,9,7,8,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step75011 : Forces 13 101 10 [1,5,0,3,0,9,7,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step134855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134856⟩, True.intro⟩, step134857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134858⟩, True.intro⟩, step134859⟩, True.intro⟩
  decide +kernel

theorem step75012 : Forces 13 101 10 [1,5,0,3,0,0,7,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step75013 : Forces 13 101 10 [1,5,0,3,0,0,7,8,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step35210 : Forces 13 101 9 [1,5,0,3,0,0,7,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step75008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75009⟩, True.intro⟩, step75010⟩, step75011⟩, True.intro⟩, True.intro⟩, step75012⟩, True.intro⟩, step75013⟩, True.intro⟩
  decide +kernel

theorem step35211 : Forces 13 101 9 [1,5,0,3,0,0,7,0,8,4,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step75014 : Forces 13 101 10 [1,5,0,3,0,0,7,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step75015 : Forces 13 101 10 [1,5,9,3,0,0,7,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step75016 : Forces 13 101 10 [1,5,0,3,9,0,7,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step211225 : Forces 13 101 12 [1,5,0,3,0,9,7,0,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step211226 : Forces 13 101 12 [1,5,11,3,0,9,7,0,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211227 : Forces 13 101 12 [1,5,0,3,11,9,7,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377232 : Forces 13 101 14 [1,5,0,3,0,9,7,11,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377233 : Forces 13 101 14 [1,5,13,3,0,9,7,11,0,4,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step377234 : Forces 13 101 14 [1,5,0,3,13,9,7,11,0,4,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377235 : Forces 13 101 14 [1,5,0,3,0,9,7,11,13,4,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step303754 : Forces 13 101 13 [1,5,0,3,0,9,7,11,0,4,8,2] [] Required := by
  refine splitGap ?_ step377232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377233⟩, True.intro⟩, step377234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211228 : Forces 13 101 12 [1,5,0,3,0,9,7,11,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303754
  decide +kernel

theorem step211229 : Forces 13 101 12 [1,5,0,3,0,9,7,0,11,4,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134860 : Forces 13 101 11 [1,5,0,3,0,9,7,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step211225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211226⟩, True.intro⟩, step211227⟩, True.intro⟩, True.intro⟩, step211228⟩, step211229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75017 : Forces 13 101 10 [1,5,0,3,0,9,7,0,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134860
  decide +kernel

theorem step211230 : Forces 13 101 12 [1,5,0,3,0,0,7,9,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211231 : Forces 13 101 12 [1,5,11,3,0,0,7,9,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211232 : Forces 13 101 12 [1,5,0,3,11,0,7,9,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377236 : Forces 13 101 14 [1,5,0,3,0,11,7,9,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377237 : Forces 13 101 14 [1,5,13,3,0,11,7,9,0,4,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377238 : Forces 13 101 14 [1,5,0,3,13,11,7,9,0,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377239 : Forces 13 101 14 [1,5,0,3,0,11,7,9,13,4,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step303755 : Forces 13 101 13 [1,5,0,3,0,11,7,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step377236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377237⟩, True.intro⟩, step377238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211233 : Forces 13 101 12 [1,5,0,3,0,11,7,9,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303755
  decide +kernel

theorem step211234 : Forces 13 101 12 [1,5,0,3,0,0,7,9,11,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step134861 : Forces 13 101 11 [1,5,0,3,0,0,7,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step211230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211231⟩, True.intro⟩, step211232⟩, step211233⟩, True.intro⟩, True.intro⟩, step211234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75018 : Forces 13 101 10 [1,5,0,3,0,0,7,9,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134861
  decide +kernel

theorem step75019 : Forces 13 101 10 [1,5,0,3,0,0,7,0,9,4,8,2] [] Required := by
  refine priced 10002 [(161,p 0x5ca41c89e39482c518828c2),(645,p 0x5ca41c89e39482c418820c2),(162,p 0x54941c89e39482c418820c2),(322,p 0x54941c89e394824418820c2),(162,p 0x54841c79e394824418820c2)] ?_
  decide +kernel

theorem step35212 : Forces 13 101 9 [1,5,0,3,0,0,7,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step75014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75015⟩, True.intro⟩, step75016⟩, step75017⟩, True.intro⟩, step75018⟩, step75019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15727 : Forces 13 101 8 [1,5,0,3,0,0,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step35206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35207⟩, True.intro⟩, step35208⟩, step35209⟩, True.intro⟩, step35210⟩, step35211⟩, True.intro⟩, step35212⟩, True.intro⟩
  decide +kernel

theorem step35213 : Forces 13 101 9 [1,5,0,3,0,0,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step35214 : Forces 13 101 9 [1,5,8,3,0,0,0,7,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step35215 : Forces 13 101 9 [1,5,0,3,8,0,0,7,0,4,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step75020 : Forces 13 101 10 [1,5,0,3,0,8,0,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75021 : Forces 13 101 10 [1,5,9,3,0,8,0,7,0,4,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step75022 : Forces 13 101 10 [1,5,0,3,9,8,0,7,0,4,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134862 : Forces 13 101 11 [1,5,0,3,0,8,9,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134863 : Forces 13 101 11 [1,5,10,3,0,8,9,7,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step134864 : Forces 13 101 11 [1,5,0,3,10,8,9,7,0,4,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134865 : Forces 13 101 11 [1,5,0,3,0,8,9,7,10,4,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step134866 : Forces 13 101 11 [1,5,0,3,0,8,9,7,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step75023 : Forces 13 101 10 [1,5,0,3,0,8,9,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step134862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134863⟩, True.intro⟩, step134864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134865⟩, True.intro⟩, step134866⟩, True.intro⟩
  decide +kernel

theorem step75024 : Forces 13 101 10 [1,5,0,3,0,8,0,7,9,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134867 : Forces 13 101 11 [1,5,0,3,0,8,0,7,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134868 : Forces 13 101 11 [1,5,10,3,0,8,0,7,0,4,9,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step134869 : Forces 13 101 11 [1,5,0,3,10,8,0,7,0,4,9,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step303756 : Forces 13 101 13 [1,5,0,3,0,8,10,7,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303757 : Forces 13 101 13 [1,5,12,3,0,8,10,7,0,4,9,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303758 : Forces 13 101 13 [1,5,0,3,12,8,10,7,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303759 : Forces 13 101 13 [1,5,0,3,0,8,10,7,12,4,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step211235 : Forces 13 101 12 [1,5,0,3,0,8,10,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step303756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303757⟩, True.intro⟩, step303758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134870 : Forces 13 101 11 [1,5,0,3,0,8,10,7,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step211235
  decide +kernel

theorem step134871 : Forces 13 101 11 [1,5,0,3,0,8,0,7,10,4,9,2] [] Required := by
  refine priced 9999 [(508,p 0x1320e61e39482c418820c2),(678,p 0x1320e61e394824418820c2),(339,p 0x111ce61e314824418820c2),(170,p 0x1e39cc34629020c6)] ?_
  decide +kernel

theorem step75025 : Forces 13 101 10 [1,5,0,3,0,8,0,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step134867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134868⟩, True.intro⟩, step134869⟩, True.intro⟩, step134870⟩, True.intro⟩, step134871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35216 : Forces 13 101 9 [1,5,0,3,0,8,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step75020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75021⟩, True.intro⟩, step75022⟩, True.intro⟩, step75023⟩, True.intro⟩, step75024⟩, True.intro⟩, step75025⟩, True.intro⟩
  decide +kernel

theorem step75026 : Forces 13 101 10 [1,5,0,3,0,0,8,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step75027 : Forces 13 101 10 [1,5,9,3,0,0,8,7,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75028 : Forces 13 101 10 [1,5,0,3,9,0,8,7,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134872 : Forces 13 101 11 [1,5,0,3,0,9,8,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134873 : Forces 13 101 11 [1,5,10,3,0,9,8,7,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step134874 : Forces 13 101 11 [1,5,0,3,10,9,8,7,0,4,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134875 : Forces 13 101 11 [1,5,0,3,0,9,8,7,10,4,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step211236 : Forces 13 101 12 [1,5,0,3,0,9,8,7,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step211237 : Forces 13 101 12 [1,5,11,3,0,9,8,7,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step211238 : Forces 13 101 12 [1,5,0,3,11,9,8,7,0,4,10,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211239 : Forces 13 101 12 [1,5,0,3,0,9,8,7,11,4,10,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step134876 : Forces 13 101 11 [1,5,0,3,0,9,8,7,0,4,10,2] [] Required := by
  refine splitGap ?_ step211236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211237⟩, True.intro⟩, step211238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75029 : Forces 13 101 10 [1,5,0,3,0,9,8,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step134872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134873⟩, True.intro⟩, step134874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134875⟩, True.intro⟩, step134876⟩, True.intro⟩
  decide +kernel

theorem step75030 : Forces 13 101 10 [1,5,0,3,0,0,8,7,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step75031 : Forces 13 101 10 [1,5,0,3,0,0,8,7,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step35217 : Forces 13 101 9 [1,5,0,3,0,0,8,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step75026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75027⟩, True.intro⟩, step75028⟩, step75029⟩, True.intro⟩, True.intro⟩, step75030⟩, True.intro⟩, step75031⟩, True.intro⟩
  decide +kernel

theorem step35218 : Forces 13 101 9 [1,5,0,3,0,0,0,7,8,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682689e31482c418820c2),(1,p 0x3262d431692689a314824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step75032 : Forces 13 101 10 [1,5,0,3,0,0,0,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step75033 : Forces 13 101 10 [1,5,9,3,0,0,0,7,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step75034 : Forces 13 101 10 [1,5,0,3,9,0,0,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step211240 : Forces 13 101 12 [1,5,0,3,0,9,0,7,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211241 : Forces 13 101 12 [1,5,11,3,0,9,0,7,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211242 : Forces 13 101 12 [1,5,0,3,11,9,0,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377240 : Forces 13 101 14 [1,5,0,3,0,9,11,7,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377241 : Forces 13 101 14 [1,5,13,3,0,9,11,7,0,4,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step438545 : Forces 13 101 16 [1,5,0,3,13,9,11,7,0,4,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438546 : Forces 13 101 16 [1,5,15,3,13,9,11,7,0,4,8,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438547 : Forces 13 101 16 [1,5,0,3,13,9,11,7,15,4,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step418310 : Forces 13 101 15 [1,5,0,3,13,9,11,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step438545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377242 : Forces 13 101 14 [1,5,0,3,13,9,11,7,0,4,8,2] [] Required := by
  refine advance 9 12 ?_ step418310
  decide +kernel

theorem step377243 : Forces 13 101 14 [1,5,0,3,0,9,11,7,13,4,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step303760 : Forces 13 101 13 [1,5,0,3,0,9,11,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step377240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377241⟩, True.intro⟩, step377242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211243 : Forces 13 101 12 [1,5,0,3,0,9,11,7,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303760
  decide +kernel

theorem step211244 : Forces 13 101 12 [1,5,0,3,0,9,0,7,11,4,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134877 : Forces 13 101 11 [1,5,0,3,0,9,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step211240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211241⟩, True.intro⟩, step211242⟩, True.intro⟩, step211243⟩, True.intro⟩, step211244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75035 : Forces 13 101 10 [1,5,0,3,0,9,0,7,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134877
  decide +kernel

theorem step211245 : Forces 13 101 12 [1,5,0,3,0,0,9,7,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211246 : Forces 13 101 12 [1,5,11,3,0,0,9,7,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211247 : Forces 13 101 12 [1,5,0,3,11,0,9,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377244 : Forces 13 101 14 [1,5,0,3,0,11,9,7,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377245 : Forces 13 101 14 [1,5,13,3,0,11,9,7,0,4,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377246 : Forces 13 101 14 [1,5,0,3,13,11,9,7,0,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377247 : Forces 13 101 14 [1,5,0,3,0,11,9,7,13,4,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step303761 : Forces 13 101 13 [1,5,0,3,0,11,9,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step377244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377245⟩, True.intro⟩, step377246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211248 : Forces 13 101 12 [1,5,0,3,0,11,9,7,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303761
  decide +kernel

theorem step211249 : Forces 13 101 12 [1,5,0,3,0,0,9,7,11,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step134878 : Forces 13 101 11 [1,5,0,3,0,0,9,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step211245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211246⟩, True.intro⟩, step211247⟩, step211248⟩, True.intro⟩, True.intro⟩, step211249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75036 : Forces 13 101 10 [1,5,0,3,0,0,9,7,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134878
  decide +kernel

theorem step75037 : Forces 13 101 10 [1,5,0,3,0,0,0,7,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step35219 : Forces 13 101 9 [1,5,0,3,0,0,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step75032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75033⟩, True.intro⟩, step75034⟩, step75035⟩, step75036⟩, True.intro⟩, step75037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15728 : Forces 13 101 8 [1,5,0,3,0,0,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step35213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35214⟩, True.intro⟩, step35215⟩, step35216⟩, step35217⟩, True.intro⟩, step35218⟩, True.intro⟩, step35219⟩, True.intro⟩
  decide +kernel

theorem step15729 : Forces 13 101 8 [1,5,0,3,0,0,0,0,7,4,0,2] [] Required := by
  refine priced 10000 [(95,p 0xc98b50c5a4caa9a239482c518828c2),(381,p 0xc98b50c5a4caa99e39482c418820c2),(95,p 0xc98b50c5a4ca699e39482c418820c2),(699,p 0xc98b50c5a4aa679e39482c418820c2),(127,p 0xc98b50c5a4aa679a314824418820c2),(79,p 0x19316a18b4933cf34629020c6)] ?_
  decide +kernel

end Pure13L101
