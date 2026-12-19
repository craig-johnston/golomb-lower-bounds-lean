import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35005 : Forces 13 101 9 [1,5,0,3,0,0,4,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35006 : Forces 13 101 9 [1,5,8,3,0,0,4,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step35007 : Forces 13 101 9 [1,5,0,3,8,0,4,0,7,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step35008 : Forces 13 101 9 [1,5,0,3,0,8,4,0,7,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step35009 : Forces 13 101 9 [1,5,0,3,0,0,4,8,7,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step35010 : Forces 13 101 9 [1,5,0,3,0,0,4,0,7,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74707 : Forces 13 101 10 [1,5,0,3,0,0,4,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74708 : Forces 13 101 10 [1,5,9,3,0,0,4,0,7,0,8,2] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step210814 : Forces 13 101 12 [1,5,0,3,9,0,4,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210815 : Forces 13 101 12 [1,5,11,3,9,0,4,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step210816 : Forces 13 101 12 [1,5,0,3,9,11,4,0,7,0,8,2] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x32629254941c420c2c418820c2),(690,p 0x5294)] ?_
  decide +kernel

theorem step210817 : Forces 13 101 12 [1,5,0,3,9,0,4,11,7,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step377011 : Forces 13 101 14 [1,5,0,3,9,0,4,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377012 : Forces 13 101 14 [1,5,13,3,9,0,4,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step377013 : Forces 13 101 14 [1,5,0,3,9,13,4,0,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step377014 : Forces 13 101 14 [1,5,0,3,9,0,4,13,7,11,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step303402 : Forces 13 101 13 [1,5,0,3,9,0,4,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step377011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377012⟩, True.intro⟩, True.intro⟩, step377013⟩, True.intro⟩, step377014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210818 : Forces 13 101 12 [1,5,0,3,9,0,4,0,7,11,8,2] [] Required := by
  refine advance 3 5 ?_ step303402
  decide +kernel

theorem step134539 : Forces 13 101 11 [1,5,0,3,9,0,4,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step210814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210815⟩, True.intro⟩, True.intro⟩, step210816⟩, True.intro⟩, step210817⟩, True.intro⟩, step210818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74709 : Forces 13 101 10 [1,5,0,3,9,0,4,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134539
  decide +kernel

theorem step74710 : Forces 13 101 10 [1,5,0,3,0,9,4,0,7,0,8,2] [] Required := by
  refine priced 10003 [(625,p 0x1931492a4a0e25061e39482c418820c2),(313,p 0x1931492a4a0e25061e394824418820c2),(312,p 0x193149264a0e25061e394824418820c2),(313,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step210819 : Forces 13 101 12 [1,5,0,3,0,0,4,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210820 : Forces 13 101 12 [1,5,11,3,0,0,4,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step210821 : Forces 13 101 12 [1,5,0,3,11,0,4,9,7,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step303403 : Forces 13 101 13 [1,5,0,3,0,11,4,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303404 : Forces 13 101 13 [1,5,12,3,0,11,4,9,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step303405 : Forces 13 101 13 [1,5,0,3,12,11,4,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303406 : Forces 13 101 13 [1,5,0,3,0,11,4,9,7,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step210822 : Forces 13 101 12 [1,5,0,3,0,11,4,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step303403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303404⟩, True.intro⟩, step303405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210823 : Forces 13 101 12 [1,5,0,3,0,0,4,9,7,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step134540 : Forces 13 101 11 [1,5,0,3,0,0,4,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step210819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210820⟩, True.intro⟩, step210821⟩, step210822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74711 : Forces 13 101 10 [1,5,0,3,0,0,4,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134540
  decide +kernel

theorem step74712 : Forces 13 101 10 [1,5,0,3,0,0,4,0,7,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step35011 : Forces 13 101 9 [1,5,0,3,0,0,4,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step74707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74708⟩, True.intro⟩, step74709⟩, step74710⟩, True.intro⟩, step74711⟩, True.intro⟩, step74712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15585 : Forces 13 101 8 [1,5,0,3,0,0,4,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step35005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35006⟩, True.intro⟩, step35007⟩, step35008⟩, True.intro⟩, step35009⟩, True.intro⟩, step35010⟩, step35011⟩, True.intro⟩
  decide +kernel

theorem step35012 : Forces 13 101 9 [1,5,0,3,0,0,4,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35013 : Forces 13 101 9 [1,5,8,3,0,0,4,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step35014 : Forces 13 101 9 [1,5,0,3,8,0,4,0,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0x64c5a8cae520e4c831441882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step74713 : Forces 13 101 10 [1,5,0,3,0,8,4,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74714 : Forces 13 101 10 [1,5,9,3,0,8,4,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74715 : Forces 13 101 10 [1,5,0,3,9,8,4,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step134541 : Forces 13 101 11 [1,5,0,3,0,8,4,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134542 : Forces 13 101 11 [1,5,10,3,0,8,4,9,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134543 : Forces 13 101 11 [1,5,0,3,10,8,4,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134544 : Forces 13 101 11 [1,5,0,3,0,8,4,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134545 : Forces 13 101 11 [1,5,0,3,0,8,4,9,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step74716 : Forces 13 101 10 [1,5,0,3,0,8,4,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step134541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134542⟩, True.intro⟩, step134543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134544⟩, True.intro⟩, step134545⟩, True.intro⟩
  decide +kernel

theorem step74717 : Forces 13 101 10 [1,5,0,3,0,8,4,0,9,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134546 : Forces 13 101 11 [1,5,0,3,0,8,4,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134547 : Forces 13 101 11 [1,5,10,3,0,8,4,0,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134548 : Forces 13 101 11 [1,5,0,3,10,8,4,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step377015 : Forces 13 101 14 [1,5,0,3,0,8,4,10,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377016 : Forces 13 101 14 [1,5,13,3,0,8,4,10,0,7,9,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step377017 : Forces 13 101 14 [1,5,0,3,13,8,4,10,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step377018 : Forces 13 101 14 [1,5,0,3,0,8,4,10,13,7,9,2] [] Required := by
  refine priced 10000 [(513,p 0x2241482c518828c2),(833,p 0x1e314824418820c2),(64,p 0x16294824418820c2),(32,p 0x162948)] ?_
  decide +kernel

theorem step303407 : Forces 13 101 13 [1,5,0,3,0,8,4,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step377015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377016⟩, True.intro⟩, step377017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210824 : Forces 13 101 12 [1,5,0,3,0,8,4,10,0,7,9,2] [] Required := by
  refine advance 5 7 ?_ step303407
  decide +kernel

theorem step134549 : Forces 13 101 11 [1,5,0,3,0,8,4,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step210824
  decide +kernel

theorem step134550 : Forces 13 101 11 [1,5,0,3,0,8,4,0,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74718 : Forces 13 101 10 [1,5,0,3,0,8,4,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step134546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134547⟩, True.intro⟩, step134548⟩, True.intro⟩, True.intro⟩, step134549⟩, step134550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35015 : Forces 13 101 9 [1,5,0,3,0,8,4,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step74713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74714⟩, True.intro⟩, step74715⟩, True.intro⟩, True.intro⟩, step74716⟩, step74717⟩, True.intro⟩, step74718⟩, True.intro⟩
  decide +kernel

theorem step74719 : Forces 13 101 10 [1,5,0,3,0,0,4,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74720 : Forces 13 101 10 [1,5,9,3,0,0,4,8,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74721 : Forces 13 101 10 [1,5,0,3,9,0,4,8,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step134551 : Forces 13 101 11 [1,5,0,3,0,9,4,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134552 : Forces 13 101 11 [1,5,10,3,0,9,4,8,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step134553 : Forces 13 101 11 [1,5,0,3,10,9,4,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134554 : Forces 13 101 11 [1,5,0,3,0,9,4,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134555 : Forces 13 101 11 [1,5,0,3,0,9,4,8,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step74722 : Forces 13 101 10 [1,5,0,3,0,9,4,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step134551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134552⟩, True.intro⟩, step134553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134554⟩, True.intro⟩, step134555⟩, True.intro⟩
  decide +kernel

theorem step74723 : Forces 13 101 10 [1,5,0,3,0,0,4,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step134556 : Forces 13 101 11 [1,5,0,3,0,0,4,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134557 : Forces 13 101 11 [1,5,10,3,0,0,4,8,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134558 : Forces 13 101 11 [1,5,0,3,10,0,4,8,0,7,9,2] [] Required := by
  refine priced 10000 [(185,p 0x64c4a0624e4c831441882c518828c2),(93,p 0x64c4a0524e44831441882c518828c2),(741,p 0x64a4a0524e44831441882c518828c2),(92,p 0x64a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step377019 : Forces 13 101 14 [1,5,0,3,0,10,4,8,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377020 : Forces 13 101 14 [1,5,13,3,0,10,4,8,0,7,9,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step377021 : Forces 13 101 14 [1,5,0,3,13,10,4,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step377022 : Forces 13 101 14 [1,5,0,3,0,10,4,8,13,7,9,2] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step303408 : Forces 13 101 13 [1,5,0,3,0,10,4,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step377019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377020⟩, True.intro⟩, step377021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210825 : Forces 13 101 12 [1,5,0,3,0,10,4,8,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step303408
  decide +kernel

theorem step134559 : Forces 13 101 11 [1,5,0,3,0,10,4,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step210825
  decide +kernel

theorem step134560 : Forces 13 101 11 [1,5,0,3,0,0,4,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step74724 : Forces 13 101 10 [1,5,0,3,0,0,4,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step134556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134557⟩, True.intro⟩, step134558⟩, step134559⟩, True.intro⟩, True.intro⟩, step134560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35016 : Forces 13 101 9 [1,5,0,3,0,0,4,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step74719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74720⟩, True.intro⟩, step74721⟩, step74722⟩, True.intro⟩, True.intro⟩, step74723⟩, True.intro⟩, step74724⟩, True.intro⟩
  decide +kernel

theorem step35017 : Forces 13 101 9 [1,5,0,3,0,0,4,0,8,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74725 : Forces 13 101 10 [1,5,0,3,0,0,4,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74726 : Forces 13 101 10 [1,5,9,3,0,0,4,0,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step210826 : Forces 13 101 12 [1,5,0,3,9,0,4,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210827 : Forces 13 101 12 [1,5,11,3,9,0,4,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210828 : Forces 13 101 12 [1,5,0,3,9,11,4,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step210829 : Forces 13 101 12 [1,5,0,3,9,0,4,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step377023 : Forces 13 101 14 [1,5,0,3,9,0,4,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377024 : Forces 13 101 14 [1,5,13,3,9,0,4,0,11,7,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step377025 : Forces 13 101 14 [1,5,0,3,9,13,4,0,11,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step377026 : Forces 13 101 14 [1,5,0,3,9,0,4,13,11,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step303409 : Forces 13 101 13 [1,5,0,3,9,0,4,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step377023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377024⟩, True.intro⟩, True.intro⟩, step377025⟩, True.intro⟩, step377026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210830 : Forces 13 101 12 [1,5,0,3,9,0,4,0,11,7,8,2] [] Required := by
  refine advance 3 5 ?_ step303409
  decide +kernel

theorem step134561 : Forces 13 101 11 [1,5,0,3,9,0,4,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step210826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210827⟩, True.intro⟩, True.intro⟩, step210828⟩, True.intro⟩, step210829⟩, step210830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74727 : Forces 13 101 10 [1,5,0,3,9,0,4,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134561
  decide +kernel

theorem step210831 : Forces 13 101 12 [1,5,0,3,0,9,4,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210832 : Forces 13 101 12 [1,5,11,3,0,9,4,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303410 : Forces 13 101 13 [1,5,0,3,11,9,4,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step303411 : Forces 13 101 13 [1,5,12,3,11,9,4,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450668 : Forces 13 101 19 [1,5,0,3,11,9,4,12,0,7,8,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450669 : Forces 13 101 19 [1,5,18,3,11,9,4,12,0,7,8,2] [] Required := by
  refine collision 0 3 4 7 24 ?_
  decide +kernel

theorem step450670 : Forces 13 101 19 [1,5,0,3,11,9,4,12,18,7,8,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step449908 : Forces 13 101 18 [1,5,0,3,11,9,4,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step450668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446639 : Forces 13 101 17 [1,5,0,3,11,9,4,12,0,7,8,2] [] Required := by
  refine advance 9 12 ?_ step449908
  decide +kernel

theorem step438493 : Forces 13 101 16 [1,5,0,3,11,9,4,12,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step446639
  decide +kernel

theorem step418227 : Forces 13 101 15 [1,5,0,3,11,9,4,12,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438493
  decide +kernel

theorem step377027 : Forces 13 101 14 [1,5,0,3,11,9,4,12,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step418227
  decide +kernel

theorem step303412 : Forces 13 101 13 [1,5,0,3,11,9,4,12,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step377027
  decide +kernel

theorem step303413 : Forces 13 101 13 [1,5,0,3,11,9,4,0,12,7,8,2] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step210833 : Forces 13 101 12 [1,5,0,3,11,9,4,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step303410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303412⟩, step303413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210834 : Forces 13 101 12 [1,5,0,3,0,9,4,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step210835 : Forces 13 101 12 [1,5,0,3,0,9,4,0,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134562 : Forces 13 101 11 [1,5,0,3,0,9,4,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step210831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210832⟩, True.intro⟩, step210833⟩, True.intro⟩, True.intro⟩, step210834⟩, step210835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74728 : Forces 13 101 10 [1,5,0,3,0,9,4,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134562
  decide +kernel

theorem step210836 : Forces 13 101 12 [1,5,0,3,0,0,4,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210837 : Forces 13 101 12 [1,5,11,3,0,0,4,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303414 : Forces 13 101 13 [1,5,0,3,11,0,4,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step303415 : Forces 13 101 13 [1,5,12,3,11,0,4,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450671 : Forces 13 101 19 [1,5,0,3,11,12,4,9,0,7,8,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450672 : Forces 13 101 19 [1,5,18,3,11,12,4,9,0,7,8,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step450673 : Forces 13 101 19 [1,5,0,3,11,12,4,9,18,7,8,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step449909 : Forces 13 101 18 [1,5,0,3,11,12,4,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step450671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446640 : Forces 13 101 17 [1,5,0,3,11,12,4,9,0,7,8,2] [] Required := by
  refine advance 9 12 ?_ step449909
  decide +kernel

theorem step438494 : Forces 13 101 16 [1,5,0,3,11,12,4,9,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step446640
  decide +kernel

theorem step418228 : Forces 13 101 15 [1,5,0,3,11,12,4,9,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438494
  decide +kernel

theorem step377028 : Forces 13 101 14 [1,5,0,3,11,12,4,9,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step418228
  decide +kernel

theorem step303416 : Forces 13 101 13 [1,5,0,3,11,12,4,9,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step377028
  decide +kernel

theorem step303417 : Forces 13 101 13 [1,5,0,3,11,0,4,9,12,7,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210838 : Forces 13 101 12 [1,5,0,3,11,0,4,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step303414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303415⟩, True.intro⟩, True.intro⟩, step303416⟩, True.intro⟩, True.intro⟩, step303417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210839 : Forces 13 101 12 [1,5,0,3,0,11,4,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step210840 : Forces 13 101 12 [1,5,0,3,0,0,4,9,11,7,8,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134563 : Forces 13 101 11 [1,5,0,3,0,0,4,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step210836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210837⟩, True.intro⟩, step210838⟩, step210839⟩, True.intro⟩, True.intro⟩, step210840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74729 : Forces 13 101 10 [1,5,0,3,0,0,4,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134563
  decide +kernel

theorem step74730 : Forces 13 101 10 [1,5,0,3,0,0,4,0,9,7,8,2] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step35018 : Forces 13 101 9 [1,5,0,3,0,0,4,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step74725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74726⟩, True.intro⟩, step74727⟩, step74728⟩, True.intro⟩, step74729⟩, step74730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15586 : Forces 13 101 8 [1,5,0,3,0,0,4,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step35012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35013⟩, True.intro⟩, step35014⟩, step35015⟩, True.intro⟩, step35016⟩, step35017⟩, True.intro⟩, step35018⟩, True.intro⟩
  decide +kernel

end Pure13L101
