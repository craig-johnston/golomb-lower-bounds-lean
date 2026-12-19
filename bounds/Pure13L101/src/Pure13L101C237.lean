import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25270 : Forces 13 101 9 [1,4,0,2,0,0,0,6,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25271 : Forces 13 101 9 [1,4,8,2,0,0,0,6,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25272 : Forces 13 101 9 [1,4,0,2,8,0,0,6,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step55968 : Forces 13 101 10 [1,4,0,2,0,8,0,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55969 : Forces 13 101 10 [1,4,9,2,0,8,0,6,0,0,7,3] [] Required := by
  refine priced 9999 [(251,p 0x1964c4a0a92731118a40c51862882942),(171,p 0x1964c4a0992731118a40c51862882942),(251,p 0x1964a4a0990730f14a40a51852882942),(164,p 0xcb24a504c839878a520528c2944),(178,p 0x32a92941320e61e2948),(105,p 0x32a92941120e61a2948),(171,p 0xcaa4a50448398314a),(181,p 0xcaa4a50447398314a),(101,p 0xca64a50447398314a),(4,p 0x324a52447398314a),(177,p 0x2e4a52447398314a),(321,p 0x12948739c294a)] ?_
  decide +kernel

theorem step55970 : Forces 13 101 10 [1,4,0,2,9,8,0,6,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step174044 : Forces 13 101 12 [1,4,0,2,0,8,9,6,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174045 : Forces 13 101 12 [1,4,11,2,0,8,9,6,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step174046 : Forces 13 101 12 [1,4,0,2,11,8,9,6,0,0,7,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step174047 : Forces 13 101 12 [1,4,0,2,0,8,9,6,11,0,7,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step262276 : Forces 13 101 13 [1,4,0,2,0,8,9,6,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262277 : Forces 13 101 13 [1,4,12,2,0,8,9,6,0,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262278 : Forces 13 101 13 [1,4,0,2,12,8,9,6,0,11,7,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step262279 : Forces 13 101 13 [1,4,0,2,0,8,9,6,12,11,7,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step174048 : Forces 13 101 12 [1,4,0,2,0,8,9,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step262276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262277⟩, True.intro⟩, step262278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107820 : Forces 13 101 11 [1,4,0,2,0,8,9,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step174044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174045⟩, True.intro⟩, step174046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174047⟩, step174048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55971 : Forces 13 101 10 [1,4,0,2,0,8,9,6,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107820
  decide +kernel

theorem step174049 : Forces 13 101 12 [1,4,0,2,0,8,0,6,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174050 : Forces 13 101 12 [1,4,11,2,0,8,0,6,9,0,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174051 : Forces 13 101 12 [1,4,0,2,11,8,0,6,9,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262280 : Forces 13 101 13 [1,4,0,2,0,8,11,6,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262281 : Forces 13 101 13 [1,4,12,2,0,8,11,6,9,0,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262282 : Forces 13 101 13 [1,4,0,2,12,8,11,6,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262283 : Forces 13 101 13 [1,4,0,2,0,8,11,6,9,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step174052 : Forces 13 101 12 [1,4,0,2,0,8,11,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step262280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262281⟩, True.intro⟩, step262282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174053 : Forces 13 101 12 [1,4,0,2,0,8,0,6,9,11,7,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107821 : Forces 13 101 11 [1,4,0,2,0,8,0,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step174049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174050⟩, True.intro⟩, step174051⟩, True.intro⟩, step174052⟩, True.intro⟩, True.intro⟩, step174053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55972 : Forces 13 101 10 [1,4,0,2,0,8,0,6,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107821
  decide +kernel

theorem step174054 : Forces 13 101 12 [1,4,0,2,0,8,0,6,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174055 : Forces 13 101 12 [1,4,11,2,0,8,0,6,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174056 : Forces 13 101 12 [1,4,0,2,11,8,0,6,0,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step174057 : Forces 13 101 12 [1,4,0,2,0,8,11,6,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step262284 : Forces 13 101 13 [1,4,0,2,0,8,0,6,11,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262285 : Forces 13 101 13 [1,4,12,2,0,8,0,6,11,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262286 : Forces 13 101 13 [1,4,0,2,12,8,0,6,11,9,7,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step262287 : Forces 13 101 13 [1,4,0,2,0,8,12,6,11,9,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174058 : Forces 13 101 12 [1,4,0,2,0,8,0,6,11,9,7,3] [] Required := by
  refine splitGap ?_ step262284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262285⟩, True.intro⟩, step262286⟩, True.intro⟩, step262287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107822 : Forces 13 101 11 [1,4,0,2,0,8,0,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step174054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174055⟩, True.intro⟩, step174056⟩, True.intro⟩, step174057⟩, True.intro⟩, step174058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55973 : Forces 13 101 10 [1,4,0,2,0,8,0,6,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107822
  decide +kernel

theorem step25273 : Forces 13 101 9 [1,4,0,2,0,8,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step55968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55969⟩, True.intro⟩, step55970⟩, True.intro⟩, step55971⟩, True.intro⟩, step55972⟩, step55973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55974 : Forces 13 101 10 [1,4,0,2,0,0,8,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55975 : Forces 13 101 10 [1,4,9,2,0,0,8,6,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step55976 : Forces 13 101 10 [1,4,0,2,9,0,8,6,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step174059 : Forces 13 101 12 [1,4,0,2,0,9,8,6,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174060 : Forces 13 101 12 [1,4,11,2,0,9,8,6,0,0,7,3] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step174061 : Forces 13 101 12 [1,4,0,2,11,9,8,6,0,0,7,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step174062 : Forces 13 101 12 [1,4,0,2,0,9,8,6,11,0,7,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step262288 : Forces 13 101 13 [1,4,0,2,0,9,8,6,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262289 : Forces 13 101 13 [1,4,12,2,0,9,8,6,0,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262290 : Forces 13 101 13 [1,4,0,2,12,9,8,6,0,11,7,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step262291 : Forces 13 101 13 [1,4,0,2,0,9,8,6,12,11,7,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step174063 : Forces 13 101 12 [1,4,0,2,0,9,8,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step262288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262289⟩, True.intro⟩, step262290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107823 : Forces 13 101 11 [1,4,0,2,0,9,8,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step174059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174060⟩, True.intro⟩, step174061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174062⟩, step174063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55977 : Forces 13 101 10 [1,4,0,2,0,9,8,6,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107823
  decide +kernel

theorem step174064 : Forces 13 101 12 [1,4,0,2,0,0,8,6,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174065 : Forces 13 101 12 [1,4,11,2,0,0,8,6,9,0,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174066 : Forces 13 101 12 [1,4,0,2,11,0,8,6,9,0,7,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262292 : Forces 13 101 13 [1,4,0,2,0,11,8,6,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262293 : Forces 13 101 13 [1,4,12,2,0,11,8,6,9,0,7,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step262294 : Forces 13 101 13 [1,4,0,2,12,11,8,6,9,0,7,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step262295 : Forces 13 101 13 [1,4,0,2,0,11,8,6,9,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step174067 : Forces 13 101 12 [1,4,0,2,0,11,8,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step262292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262293⟩, True.intro⟩, step262294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174068 : Forces 13 101 12 [1,4,0,2,0,0,8,6,9,11,7,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step107824 : Forces 13 101 11 [1,4,0,2,0,0,8,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step174064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174065⟩, True.intro⟩, step174066⟩, step174067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55978 : Forces 13 101 10 [1,4,0,2,0,0,8,6,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107824
  decide +kernel

theorem step174069 : Forces 13 101 12 [1,4,0,2,0,0,8,6,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174070 : Forces 13 101 12 [1,4,11,2,0,0,8,6,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262296 : Forces 13 101 13 [1,4,0,2,11,0,8,6,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step262297 : Forces 13 101 13 [1,4,12,2,11,0,8,6,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step432985 : Forces 13 101 16 [1,4,0,2,11,12,8,6,0,9,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432986 : Forces 13 101 16 [1,4,15,2,11,12,8,6,0,9,7,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step432987 : Forces 13 101 16 [1,4,0,2,11,12,8,6,15,9,7,3] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step405926 : Forces 13 101 15 [1,4,0,2,11,12,8,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step432985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353097 : Forces 13 101 14 [1,4,0,2,11,12,8,6,0,9,7,3] [] Required := by
  refine advance 6 8 ?_ step405926
  decide +kernel

theorem step262298 : Forces 13 101 13 [1,4,0,2,11,12,8,6,0,9,7,3] [] Required := by
  refine advance 3 5 ?_ step353097
  decide +kernel

theorem step262299 : Forces 13 101 13 [1,4,0,2,11,0,8,6,12,9,7,3] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step174071 : Forces 13 101 12 [1,4,0,2,11,0,8,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step262296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262297⟩, True.intro⟩, True.intro⟩, step262298⟩, True.intro⟩, True.intro⟩, step262299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174072 : Forces 13 101 12 [1,4,0,2,0,11,8,6,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174073 : Forces 13 101 12 [1,4,0,2,0,0,8,6,11,9,7,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step107825 : Forces 13 101 11 [1,4,0,2,0,0,8,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step174069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174070⟩, True.intro⟩, step174071⟩, step174072⟩, True.intro⟩, True.intro⟩, step174073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55979 : Forces 13 101 10 [1,4,0,2,0,0,8,6,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107825
  decide +kernel

theorem step25274 : Forces 13 101 9 [1,4,0,2,0,0,8,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step55974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55975⟩, True.intro⟩, step55976⟩, step55977⟩, True.intro⟩, True.intro⟩, step55978⟩, step55979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55980 : Forces 13 101 10 [1,4,0,2,0,0,0,6,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step55981 : Forces 13 101 10 [1,4,9,2,0,0,0,6,8,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step55982 : Forces 13 101 10 [1,4,0,2,9,0,0,6,8,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314918a4154c8314418834518828c2),(714,p 0x19314916a41344731439882c518828c2),(715,p 0x294a1e318c),(357,p 0x1e318c)] ?_
  decide +kernel

theorem step174074 : Forces 13 101 12 [1,4,0,2,0,9,0,6,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174075 : Forces 13 101 12 [1,4,11,2,0,9,0,6,8,0,7,3] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step174076 : Forces 13 101 12 [1,4,0,2,11,9,0,6,8,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262300 : Forces 13 101 13 [1,4,0,2,0,9,11,6,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262301 : Forces 13 101 13 [1,4,12,2,0,9,11,6,8,0,7,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step262302 : Forces 13 101 13 [1,4,0,2,12,9,11,6,8,0,7,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step262303 : Forces 13 101 13 [1,4,0,2,0,9,11,6,8,12,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174077 : Forces 13 101 12 [1,4,0,2,0,9,11,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step262300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262301⟩, True.intro⟩, step262302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174078 : Forces 13 101 12 [1,4,0,2,0,9,0,6,8,11,7,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107826 : Forces 13 101 11 [1,4,0,2,0,9,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step174074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174075⟩, True.intro⟩, step174076⟩, True.intro⟩, step174077⟩, True.intro⟩, True.intro⟩, step174078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55983 : Forces 13 101 10 [1,4,0,2,0,9,0,6,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107826
  decide +kernel

theorem step174079 : Forces 13 101 12 [1,4,0,2,0,0,9,6,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174080 : Forces 13 101 12 [1,4,11,2,0,0,9,6,8,0,7,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step174081 : Forces 13 101 12 [1,4,0,2,11,0,9,6,8,0,7,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262304 : Forces 13 101 13 [1,4,0,2,0,11,9,6,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262305 : Forces 13 101 13 [1,4,12,2,0,11,9,6,8,0,7,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step262306 : Forces 13 101 13 [1,4,0,2,12,11,9,6,8,0,7,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step262307 : Forces 13 101 13 [1,4,0,2,0,11,9,6,8,12,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174082 : Forces 13 101 12 [1,4,0,2,0,11,9,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step262304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262305⟩, True.intro⟩, step262306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174083 : Forces 13 101 12 [1,4,0,2,0,0,9,6,8,11,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step107827 : Forces 13 101 11 [1,4,0,2,0,0,9,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step174079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174080⟩, True.intro⟩, step174081⟩, step174082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55984 : Forces 13 101 10 [1,4,0,2,0,0,9,6,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107827
  decide +kernel

theorem step55985 : Forces 13 101 10 [1,4,0,2,0,0,0,6,8,9,7,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step25275 : Forces 13 101 9 [1,4,0,2,0,0,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step55980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55981⟩, True.intro⟩, step55982⟩, step55983⟩, step55984⟩, True.intro⟩, True.intro⟩, step55985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55986 : Forces 13 101 10 [1,4,0,2,0,0,0,6,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step55987 : Forces 13 101 10 [1,4,9,2,0,0,0,6,0,8,7,3] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step55988 : Forces 13 101 10 [1,4,0,2,9,0,0,6,0,8,7,3] [] Required := by
  refine priced 9 [(1,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step174084 : Forces 13 101 12 [1,4,0,2,0,9,0,6,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174085 : Forces 13 101 12 [1,4,11,2,0,9,0,6,0,8,7,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step174086 : Forces 13 101 12 [1,4,0,2,11,9,0,6,0,8,7,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step262308 : Forces 13 101 13 [1,4,0,2,0,9,11,6,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262309 : Forces 13 101 13 [1,4,12,2,0,9,11,6,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step353098 : Forces 13 101 14 [1,4,0,2,12,9,11,6,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353099 : Forces 13 101 14 [1,4,13,2,12,9,11,6,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step353100 : Forces 13 101 14 [1,4,0,2,12,9,11,6,13,8,7,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step262310 : Forces 13 101 13 [1,4,0,2,12,9,11,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step353098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262311 : Forces 13 101 13 [1,4,0,2,0,9,11,6,12,8,7,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step174087 : Forces 13 101 12 [1,4,0,2,0,9,11,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step262308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262309⟩, True.intro⟩, step262310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174088 : Forces 13 101 12 [1,4,0,2,0,9,0,6,11,8,7,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107828 : Forces 13 101 11 [1,4,0,2,0,9,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step174084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174085⟩, True.intro⟩, step174086⟩, True.intro⟩, step174087⟩, True.intro⟩, step174088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55989 : Forces 13 101 10 [1,4,0,2,0,9,0,6,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step107828
  decide +kernel

theorem step55990 : Forces 13 101 10 [1,4,0,2,0,0,9,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step55991 : Forces 13 101 10 [1,4,0,2,0,0,0,6,9,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step25276 : Forces 13 101 9 [1,4,0,2,0,0,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step55986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55987⟩, True.intro⟩, step55988⟩, step55989⟩, step55990⟩, True.intro⟩, step55991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11417 : Forces 13 101 8 [1,4,0,2,0,0,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step25270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25271⟩, True.intro⟩, step25272⟩, step25273⟩, step25274⟩, True.intro⟩, step25275⟩, step25276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11418 : Forces 13 101 8 [1,4,0,2,0,0,0,0,6,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step11419 : Forces 13 101 8 [1,4,7,2,0,0,0,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb262926534d11ca40a51852882942),(1,p 0x1964c5249a689e3148),(1,p 0x64c5289a279a2948)] ?_
  decide +kernel

theorem step11420 : Forces 13 101 8 [1,4,0,2,7,0,0,0,6,0,0,3] [] Required := by
  refine priced 10003 [(133,p 0xcb262926554c9314418834618830c2),(534,p 0xcb262926554c831439882c518828c2),(400,p 0xcb2629255344731439882c518828c2),(266,p 0x19294a1e318c),(267,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11421 : Forces 13 101 8 [1,4,0,2,0,7,0,0,6,0,0,3] [] Required := by
  refine priced 17 [(1,p 0xcb2629265524e61e394834518828c2),(1,p 0xcb2629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step11422 : Forces 13 101 8 [1,4,0,2,0,0,7,0,6,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step11423 : Forces 13 101 8 [1,4,0,2,0,0,0,7,6,0,0,3] [] Required := by
  refine priced 10000 [(133,p 0xcb2629231482a9a2414834618830c2),(267,p 0xcb2629231482a9a241482c518828c2),(400,p 0xcb2629231482a99e39482c518828c2),(400,p 0xcb2529229482689a314824418820c2),(400,p 0xb5ac318c)] ?_
  decide +kernel

theorem step11424 : Forces 13 101 8 [1,4,0,2,0,0,0,0,6,7,0,3] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25277 : Forces 13 101 9 [1,4,0,2,0,0,0,0,6,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step25278 : Forces 13 101 9 [1,4,8,2,0,0,0,0,6,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25279 : Forces 13 101 9 [1,4,0,2,8,0,0,0,6,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step55992 : Forces 13 101 10 [1,4,0,2,0,8,0,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55993 : Forces 13 101 10 [1,4,9,2,0,8,0,0,6,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce61a2948)] ?_
  decide +kernel

theorem step55994 : Forces 13 101 10 [1,4,0,2,9,8,0,0,6,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932a92730839441c834518828c2),(714,p 0x1931492e990730739439c82c518828c2),(715,p 0x294a2239ce),(357,p 0x39ce)] ?_
  decide +kernel

theorem step55995 : Forces 13 101 10 [1,4,0,2,0,8,9,0,6,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174089 : Forces 13 101 12 [1,4,0,2,0,8,0,9,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174090 : Forces 13 101 12 [1,4,11,2,0,8,0,9,6,0,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174091 : Forces 13 101 12 [1,4,0,2,11,8,0,9,6,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262312 : Forces 13 101 13 [1,4,0,2,0,8,11,9,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262313 : Forces 13 101 13 [1,4,12,2,0,8,11,9,6,0,7,3] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step262314 : Forces 13 101 13 [1,4,0,2,12,8,11,9,6,0,7,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step262315 : Forces 13 101 13 [1,4,0,2,0,8,11,9,6,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step174092 : Forces 13 101 12 [1,4,0,2,0,8,11,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step262312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262313⟩, True.intro⟩, step262314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174093 : Forces 13 101 12 [1,4,0,2,0,8,0,9,6,11,7,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107829 : Forces 13 101 11 [1,4,0,2,0,8,0,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step174089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174090⟩, True.intro⟩, step174091⟩, True.intro⟩, step174092⟩, True.intro⟩, True.intro⟩, step174093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55996 : Forces 13 101 10 [1,4,0,2,0,8,0,9,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107829
  decide +kernel

theorem step55997 : Forces 13 101 10 [1,4,0,2,0,8,0,0,6,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25280 : Forces 13 101 9 [1,4,0,2,0,8,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step55992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55993⟩, True.intro⟩, step55994⟩, True.intro⟩, step55995⟩, step55996⟩, True.intro⟩, step55997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55998 : Forces 13 101 10 [1,4,0,2,0,0,8,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55999 : Forces 13 101 10 [1,4,9,2,0,0,8,0,6,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step56000 : Forces 13 101 10 [1,4,0,2,9,0,8,0,6,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932520e4c8314418834518828c2),(714,p 0x1931492e4a0e44731439882c518828c2),(715,p 0x14a508420318c),(357,p 0x318c)] ?_
  decide +kernel

theorem step56001 : Forces 13 101 10 [1,4,0,2,0,9,8,0,6,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step56002 : Forces 13 101 10 [1,4,0,2,0,0,8,9,6,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0x19314918a40a51c99e39482c518828c2),(370,p 0xc98a48a52099e39482c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step56003 : Forces 13 101 10 [1,4,0,2,0,0,8,0,6,9,7,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25281 : Forces 13 101 9 [1,4,0,2,0,0,8,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step55998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55999⟩, True.intro⟩, step56000⟩, step56001⟩, True.intro⟩, step56002⟩, True.intro⟩, step56003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56004 : Forces 13 101 10 [1,4,0,2,0,0,0,8,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step56005 : Forces 13 101 10 [1,4,9,2,0,0,0,8,6,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step56006 : Forces 13 101 10 [1,4,0,2,9,0,0,8,6,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314918a4154c8314418834518828c2),(714,p 0x19314916a41344731439882c518828c2),(715,p 0x294a1e318c),(357,p 0x1e318c)] ?_
  decide +kernel

theorem step174094 : Forces 13 101 12 [1,4,0,2,0,9,0,8,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174095 : Forces 13 101 12 [1,4,11,2,0,9,0,8,6,0,7,3] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step174096 : Forces 13 101 12 [1,4,0,2,11,9,0,8,6,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262316 : Forces 13 101 13 [1,4,0,2,0,9,11,8,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262317 : Forces 13 101 13 [1,4,12,2,0,9,11,8,6,0,7,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step262318 : Forces 13 101 13 [1,4,0,2,12,9,11,8,6,0,7,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step262319 : Forces 13 101 13 [1,4,0,2,0,9,11,8,6,12,7,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step174097 : Forces 13 101 12 [1,4,0,2,0,9,11,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step262316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262317⟩, True.intro⟩, step262318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174098 : Forces 13 101 12 [1,4,0,2,0,9,0,8,6,11,7,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107830 : Forces 13 101 11 [1,4,0,2,0,9,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step174094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174095⟩, True.intro⟩, step174096⟩, True.intro⟩, step174097⟩, True.intro⟩, True.intro⟩, step174098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56007 : Forces 13 101 10 [1,4,0,2,0,9,0,8,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107830
  decide +kernel

theorem step56008 : Forces 13 101 10 [1,4,0,2,0,0,9,8,6,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0x19314918a40a51c99e39482c518828c2),(370,p 0xc98a48a52099e39482c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step56009 : Forces 13 101 10 [1,4,0,2,0,0,0,8,6,9,7,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step25282 : Forces 13 101 9 [1,4,0,2,0,0,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step56004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56005⟩, True.intro⟩, step56006⟩, step56007⟩, step56008⟩, True.intro⟩, True.intro⟩, step56009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25283 : Forces 13 101 9 [1,4,0,2,0,0,0,0,6,8,7,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step11425 : Forces 13 101 8 [1,4,0,2,0,0,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step25277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25278⟩, True.intro⟩, step25279⟩, step25280⟩, step25281⟩, step25282⟩, True.intro⟩, step25283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4671 : Forces 13 101 7 [1,4,0,2,0,0,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step11418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11419⟩, True.intro⟩, step11420⟩, step11421⟩, step11422⟩, step11423⟩, True.intro⟩, step11424⟩, step11425⟩, True.intro⟩
  decide +kernel

end Pure13L101
