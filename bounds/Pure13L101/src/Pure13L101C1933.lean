import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46451 : Forces 13 101 9 [3,1,0,6,0,0,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46452 : Forces 13 101 9 [3,1,8,6,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step95298 : Forces 13 101 10 [3,1,0,6,8,0,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95299 : Forces 13 101 10 [3,1,9,6,8,0,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step95300 : Forces 13 101 10 [3,1,0,6,8,9,5,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step95301 : Forces 13 101 10 [3,1,0,6,8,0,5,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step95302 : Forces 13 101 10 [3,1,0,6,8,0,5,0,9,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step159795 : Forces 13 101 11 [3,1,0,6,8,0,5,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step159796 : Forces 13 101 11 [3,1,10,6,8,0,5,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159797 : Forces 13 101 11 [3,1,0,6,8,10,5,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step159798 : Forces 13 101 11 [3,1,0,6,8,0,5,10,0,7,9,2] [] Required := by
  refine priced 9999 [(222,p 0x64c4a0524e4c831441882c518828c2),(222,p 0x64c4a0524e44831441882c518828c2),(445,p 0x64a4a0524e44831441882c518828c2),(222,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step159799 : Forces 13 101 11 [3,1,0,6,8,0,5,0,10,7,9,2] [] Required := by
  refine priced 25 [(1,p 0x32520e4c831439882c518828c2),(2,p 0x2a520e44731439882c518820c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step95303 : Forces 13 101 10 [3,1,0,6,8,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step159795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159796⟩, True.intro⟩, True.intro⟩, step159797⟩, True.intro⟩, step159798⟩, step159799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46453 : Forces 13 101 9 [3,1,0,6,8,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step95298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95299⟩, True.intro⟩, True.intro⟩, step95300⟩, True.intro⟩, step95301⟩, step95302⟩, True.intro⟩, step95303⟩, True.intro⟩
  decide +kernel

theorem step95304 : Forces 13 101 10 [3,1,0,6,0,8,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95305 : Forces 13 101 10 [3,1,9,6,0,8,5,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95306 : Forces 13 101 10 [3,1,0,6,9,8,5,0,0,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step159800 : Forces 13 101 11 [3,1,0,6,0,8,5,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159801 : Forces 13 101 11 [3,1,10,6,0,8,5,9,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159802 : Forces 13 101 11 [3,1,0,6,10,8,5,9,0,7,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159803 : Forces 13 101 11 [3,1,0,6,0,8,5,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step244073 : Forces 13 101 12 [3,1,0,6,0,8,5,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step244074 : Forces 13 101 12 [3,1,11,6,0,8,5,9,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step244075 : Forces 13 101 12 [3,1,0,6,11,8,5,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step244076 : Forces 13 101 12 [3,1,0,6,0,8,5,9,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step159804 : Forces 13 101 11 [3,1,0,6,0,8,5,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step244073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244074⟩, True.intro⟩, step244075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95307 : Forces 13 101 10 [3,1,0,6,0,8,5,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step159800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159801⟩, True.intro⟩, step159802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159803⟩, True.intro⟩, step159804⟩, True.intro⟩
  decide +kernel

theorem step95308 : Forces 13 101 10 [3,1,0,6,0,8,5,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159805 : Forces 13 101 11 [3,1,0,6,0,8,5,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159806 : Forces 13 101 11 [3,1,10,6,0,8,5,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159807 : Forces 13 101 11 [3,1,0,6,10,8,5,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step339919 : Forces 13 101 13 [3,1,0,6,0,8,5,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339920 : Forces 13 101 13 [3,1,12,6,0,8,5,10,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step339921 : Forces 13 101 13 [3,1,0,6,12,8,5,10,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step339922 : Forces 13 101 13 [3,1,0,6,0,8,5,10,12,7,9,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step244077 : Forces 13 101 12 [3,1,0,6,0,8,5,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step339919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339920⟩, True.intro⟩, step339921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159808 : Forces 13 101 11 [3,1,0,6,0,8,5,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step244077
  decide +kernel

theorem step159809 : Forces 13 101 11 [3,1,0,6,0,8,5,0,10,7,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step95309 : Forces 13 101 10 [3,1,0,6,0,8,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step159805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159806⟩, True.intro⟩, step159807⟩, True.intro⟩, True.intro⟩, step159808⟩, step159809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46454 : Forces 13 101 9 [3,1,0,6,0,8,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step95304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95305⟩, True.intro⟩, step95306⟩, True.intro⟩, True.intro⟩, step95307⟩, step95308⟩, True.intro⟩, step95309⟩, True.intro⟩
  decide +kernel

theorem step95310 : Forces 13 101 10 [3,1,0,6,0,0,5,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95311 : Forces 13 101 10 [3,1,9,6,0,0,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95312 : Forces 13 101 10 [3,1,0,6,9,0,5,8,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step159810 : Forces 13 101 11 [3,1,0,6,0,9,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159811 : Forces 13 101 11 [3,1,10,6,0,9,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step159812 : Forces 13 101 11 [3,1,0,6,10,9,5,8,0,7,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159813 : Forces 13 101 11 [3,1,0,6,0,9,5,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step244078 : Forces 13 101 12 [3,1,0,6,0,9,5,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step244079 : Forces 13 101 12 [3,1,11,6,0,9,5,8,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step244080 : Forces 13 101 12 [3,1,0,6,11,9,5,8,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step244081 : Forces 13 101 12 [3,1,0,6,0,9,5,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159814 : Forces 13 101 11 [3,1,0,6,0,9,5,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step244078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244079⟩, True.intro⟩, step244080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95313 : Forces 13 101 10 [3,1,0,6,0,9,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step159810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159811⟩, True.intro⟩, step159812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159813⟩, True.intro⟩, step159814⟩, True.intro⟩
  decide +kernel

theorem step95314 : Forces 13 101 10 [3,1,0,6,0,0,5,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step159815 : Forces 13 101 11 [3,1,0,6,0,0,5,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step159816 : Forces 13 101 11 [3,1,10,6,0,0,5,8,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159817 : Forces 13 101 11 [3,1,0,6,10,0,5,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step339923 : Forces 13 101 13 [3,1,0,6,0,10,5,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339924 : Forces 13 101 13 [3,1,12,6,0,10,5,8,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step339925 : Forces 13 101 13 [3,1,0,6,12,10,5,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step339926 : Forces 13 101 13 [3,1,0,6,0,10,5,8,12,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244082 : Forces 13 101 12 [3,1,0,6,0,10,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step339923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339924⟩, True.intro⟩, step339925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159818 : Forces 13 101 11 [3,1,0,6,0,10,5,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step244082
  decide +kernel

theorem step159819 : Forces 13 101 11 [3,1,0,6,0,0,5,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step95315 : Forces 13 101 10 [3,1,0,6,0,0,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step159815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159816⟩, True.intro⟩, step159817⟩, step159818⟩, True.intro⟩, True.intro⟩, step159819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46455 : Forces 13 101 9 [3,1,0,6,0,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step95310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95311⟩, True.intro⟩, step95312⟩, step95313⟩, True.intro⟩, True.intro⟩, step95314⟩, True.intro⟩, step95315⟩, True.intro⟩
  decide +kernel

theorem step46456 : Forces 13 101 9 [3,1,0,6,0,0,5,0,8,7,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step95316 : Forces 13 101 10 [3,1,0,6,0,0,5,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step95317 : Forces 13 101 10 [3,1,9,6,0,0,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95318 : Forces 13 101 10 [3,1,0,6,9,0,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step244083 : Forces 13 101 12 [3,1,0,6,0,9,5,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244084 : Forces 13 101 12 [3,1,11,6,0,9,5,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step244085 : Forces 13 101 12 [3,1,0,6,11,9,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step339927 : Forces 13 101 13 [3,1,0,6,0,9,5,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339928 : Forces 13 101 13 [3,1,12,6,0,9,5,11,0,7,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399071 : Forces 13 101 14 [3,1,0,6,12,9,5,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399072 : Forces 13 101 14 [3,1,13,6,12,9,5,11,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399073 : Forces 13 101 14 [3,1,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x2c518828c2)] ?_
  decide +kernel

theorem step339929 : Forces 13 101 13 [3,1,0,6,12,9,5,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step399071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339930 : Forces 13 101 13 [3,1,0,6,0,9,5,11,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step244086 : Forces 13 101 12 [3,1,0,6,0,9,5,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step339927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339928⟩, True.intro⟩, step339929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244087 : Forces 13 101 12 [3,1,0,6,0,9,5,0,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159820 : Forces 13 101 11 [3,1,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step244083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244084⟩, True.intro⟩, step244085⟩, True.intro⟩, True.intro⟩, step244086⟩, step244087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95319 : Forces 13 101 10 [3,1,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159820
  decide +kernel

theorem step244088 : Forces 13 101 12 [3,1,0,6,0,0,5,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244089 : Forces 13 101 12 [3,1,11,6,0,0,5,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step244090 : Forces 13 101 12 [3,1,0,6,11,0,5,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step339931 : Forces 13 101 13 [3,1,0,6,0,11,5,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339932 : Forces 13 101 13 [3,1,12,6,0,11,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step399074 : Forces 13 101 14 [3,1,0,6,12,11,5,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399075 : Forces 13 101 14 [3,1,13,6,12,11,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399076 : Forces 13 101 14 [3,1,0,6,12,11,5,9,13,7,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step339933 : Forces 13 101 13 [3,1,0,6,12,11,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step399074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339934 : Forces 13 101 13 [3,1,0,6,0,11,5,9,12,7,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step244091 : Forces 13 101 12 [3,1,0,6,0,11,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step339931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339932⟩, True.intro⟩, step339933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244092 : Forces 13 101 12 [3,1,0,6,0,0,5,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step159821 : Forces 13 101 11 [3,1,0,6,0,0,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step244088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244089⟩, True.intro⟩, step244090⟩, step244091⟩, True.intro⟩, True.intro⟩, step244092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95320 : Forces 13 101 10 [3,1,0,6,0,0,5,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159821
  decide +kernel

theorem step244093 : Forces 13 101 12 [3,1,0,6,0,0,5,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244094 : Forces 13 101 12 [3,1,11,6,0,0,5,0,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step244095 : Forces 13 101 12 [3,1,0,6,11,0,5,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step244096 : Forces 13 101 12 [3,1,0,6,0,11,5,0,9,7,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step244097 : Forces 13 101 12 [3,1,0,6,0,0,5,11,9,7,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step159822 : Forces 13 101 11 [3,1,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step244093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244094⟩, True.intro⟩, step244095⟩, step244096⟩, True.intro⟩, step244097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95321 : Forces 13 101 10 [3,1,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159822
  decide +kernel

theorem step46457 : Forces 13 101 9 [3,1,0,6,0,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step95316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95317⟩, True.intro⟩, step95318⟩, step95319⟩, True.intro⟩, step95320⟩, step95321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20353 : Forces 13 101 8 [3,1,0,6,0,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46452⟩, True.intro⟩, step46453⟩, step46454⟩, True.intro⟩, step46455⟩, step46456⟩, True.intro⟩, step46457⟩, True.intro⟩
  decide +kernel

end Pure13L101
