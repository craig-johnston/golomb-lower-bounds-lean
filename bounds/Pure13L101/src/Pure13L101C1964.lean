import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46828 : Forces 13 101 9 [3,1,0,7,0,0,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step46829 : Forces 13 101 9 [3,1,8,7,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step96056 : Forces 13 101 10 [3,1,0,7,8,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step96057 : Forces 13 101 10 [3,1,9,7,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step96058 : Forces 13 101 10 [3,1,0,7,8,9,0,5,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step96059 : Forces 13 101 10 [3,1,0,7,8,0,9,5,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96060 : Forces 13 101 10 [3,1,0,7,8,0,0,5,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step96061 : Forces 13 101 10 [3,1,0,7,8,0,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step46830 : Forces 13 101 9 [3,1,0,7,8,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96057⟩, True.intro⟩, True.intro⟩, step96058⟩, step96059⟩, True.intro⟩, step96060⟩, True.intro⟩, step96061⟩, True.intro⟩
  decide +kernel

theorem step96062 : Forces 13 101 10 [3,1,0,7,0,8,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96063 : Forces 13 101 10 [3,1,9,7,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96064 : Forces 13 101 10 [3,1,0,7,9,8,0,5,0,6,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step160740 : Forces 13 101 11 [3,1,0,7,0,8,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160741 : Forces 13 101 11 [3,1,10,7,0,8,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160742 : Forces 13 101 11 [3,1,0,7,10,8,9,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step160743 : Forces 13 101 11 [3,1,0,7,0,8,9,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step245342 : Forces 13 101 12 [3,1,0,7,0,8,9,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step245343 : Forces 13 101 12 [3,1,11,7,0,8,9,5,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step245344 : Forces 13 101 12 [3,1,0,7,11,8,9,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step245345 : Forces 13 101 12 [3,1,0,7,0,8,9,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160744 : Forces 13 101 11 [3,1,0,7,0,8,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step245342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245343⟩, True.intro⟩, step245344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96065 : Forces 13 101 10 [3,1,0,7,0,8,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160741⟩, True.intro⟩, step160742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160743⟩, True.intro⟩, step160744⟩, True.intro⟩
  decide +kernel

theorem step96066 : Forces 13 101 10 [3,1,0,7,0,8,0,5,9,6,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160745 : Forces 13 101 11 [3,1,0,7,0,8,0,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160746 : Forces 13 101 11 [3,1,10,7,0,8,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160747 : Forces 13 101 11 [3,1,0,7,10,8,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160748 : Forces 13 101 11 [3,1,0,7,0,8,10,5,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160749 : Forces 13 101 11 [3,1,0,7,0,8,0,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96067 : Forces 13 101 10 [3,1,0,7,0,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step160745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160746⟩, True.intro⟩, step160747⟩, True.intro⟩, step160748⟩, True.intro⟩, step160749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46831 : Forces 13 101 9 [3,1,0,7,0,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96063⟩, True.intro⟩, step96064⟩, True.intro⟩, step96065⟩, True.intro⟩, step96066⟩, True.intro⟩, step96067⟩, True.intro⟩
  decide +kernel

theorem step96068 : Forces 13 101 10 [3,1,0,7,0,0,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96069 : Forces 13 101 10 [3,1,9,7,0,0,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step96070 : Forces 13 101 10 [3,1,0,7,9,0,8,5,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step160750 : Forces 13 101 11 [3,1,0,7,0,9,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160751 : Forces 13 101 11 [3,1,10,7,0,9,8,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step160752 : Forces 13 101 11 [3,1,0,7,10,9,8,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step160753 : Forces 13 101 11 [3,1,0,7,0,9,8,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step245346 : Forces 13 101 12 [3,1,0,7,0,9,8,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step245347 : Forces 13 101 12 [3,1,11,7,0,9,8,5,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step245348 : Forces 13 101 12 [3,1,0,7,11,9,8,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step245349 : Forces 13 101 12 [3,1,0,7,0,9,8,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160754 : Forces 13 101 11 [3,1,0,7,0,9,8,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step245346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245347⟩, True.intro⟩, step245348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96071 : Forces 13 101 10 [3,1,0,7,0,9,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160751⟩, True.intro⟩, step160752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160753⟩, True.intro⟩, step160754⟩, True.intro⟩
  decide +kernel

theorem step96072 : Forces 13 101 10 [3,1,0,7,0,0,8,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step160755 : Forces 13 101 11 [3,1,0,7,0,0,8,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160756 : Forces 13 101 11 [3,1,10,7,0,0,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160757 : Forces 13 101 11 [3,1,0,7,10,0,8,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step341407 : Forces 13 101 13 [3,1,0,7,0,10,8,5,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341408 : Forces 13 101 13 [3,1,12,7,0,10,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step430598 : Forces 13 101 15 [3,1,0,7,12,10,8,5,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430599 : Forces 13 101 15 [3,1,14,7,12,10,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430600 : Forces 13 101 15 [3,1,0,7,12,10,8,5,14,6,9,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step399979 : Forces 13 101 14 [3,1,0,7,12,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step430598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341409 : Forces 13 101 13 [3,1,0,7,12,10,8,5,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step399979
  decide +kernel

theorem step341410 : Forces 13 101 13 [3,1,0,7,0,10,8,5,12,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245350 : Forces 13 101 12 [3,1,0,7,0,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step341407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341408⟩, True.intro⟩, step341409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160758 : Forces 13 101 11 [3,1,0,7,0,10,8,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step245350
  decide +kernel

theorem step160759 : Forces 13 101 11 [3,1,0,7,0,0,8,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96073 : Forces 13 101 10 [3,1,0,7,0,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step160755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160756⟩, True.intro⟩, step160757⟩, step160758⟩, True.intro⟩, True.intro⟩, step160759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46832 : Forces 13 101 9 [3,1,0,7,0,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96069⟩, True.intro⟩, step96070⟩, step96071⟩, True.intro⟩, True.intro⟩, step96072⟩, True.intro⟩, step96073⟩, True.intro⟩
  decide +kernel

theorem step46833 : Forces 13 101 9 [3,1,0,7,0,0,0,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step96074 : Forces 13 101 10 [3,1,0,7,0,0,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step96075 : Forces 13 101 10 [3,1,9,7,0,0,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96076 : Forces 13 101 10 [3,1,0,7,9,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step245351 : Forces 13 101 12 [3,1,0,7,0,9,0,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245352 : Forces 13 101 12 [3,1,11,7,0,9,0,5,0,6,8,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step341411 : Forces 13 101 13 [3,1,0,7,11,9,0,5,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341412 : Forces 13 101 13 [3,1,12,7,11,9,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step399980 : Forces 13 101 14 [3,1,0,7,11,9,12,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399981 : Forces 13 101 14 [3,1,13,7,11,9,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step399982 : Forces 13 101 14 [3,1,0,7,11,9,12,5,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step341413 : Forces 13 101 13 [3,1,0,7,11,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step399980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341414 : Forces 13 101 13 [3,1,0,7,11,9,0,5,12,6,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step245353 : Forces 13 101 12 [3,1,0,7,11,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step341411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341413⟩, True.intro⟩, step341414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245354 : Forces 13 101 12 [3,1,0,7,0,9,11,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step245355 : Forces 13 101 12 [3,1,0,7,0,9,0,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step160760 : Forces 13 101 11 [3,1,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step245351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245352⟩, True.intro⟩, step245353⟩, True.intro⟩, step245354⟩, True.intro⟩, step245355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96077 : Forces 13 101 10 [3,1,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160760
  decide +kernel

theorem step96078 : Forces 13 101 10 [3,1,0,7,0,0,9,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step96079 : Forces 13 101 10 [3,1,0,7,0,0,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step46834 : Forces 13 101 9 [3,1,0,7,0,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step96074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96075⟩, True.intro⟩, step96076⟩, step96077⟩, step96078⟩, True.intro⟩, step96079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20445 : Forces 13 101 8 [3,1,0,7,0,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step46828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46829⟩, True.intro⟩, step46830⟩, step46831⟩, step46832⟩, True.intro⟩, step46833⟩, True.intro⟩, step46834⟩, True.intro⟩
  decide +kernel

theorem step46835 : Forces 13 101 9 [3,1,0,0,7,0,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step160761 : Forces 13 101 11 [3,1,8,0,7,0,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step160762 : Forces 13 101 11 [3,1,8,10,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step245356 : Forces 13 101 12 [3,1,8,0,7,10,0,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245357 : Forces 13 101 12 [3,1,8,11,7,10,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step399983 : Forces 13 101 14 [3,1,8,0,7,10,11,5,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step399984 : Forces 13 101 14 [3,1,8,13,7,10,11,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step399985 : Forces 13 101 14 [3,1,8,0,7,10,11,5,13,6,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b48c5a078c41862083102),(568,p 0x64c5a82108)] ?_
  decide +kernel

theorem step399986 : Forces 13 101 14 [3,1,8,0,7,10,11,5,0,6,13,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341415 : Forces 13 101 13 [3,1,8,0,7,10,11,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step399983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399985⟩, True.intro⟩, step399986⟩, True.intro⟩
  decide +kernel

theorem step245358 : Forces 13 101 12 [3,1,8,0,7,10,11,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step341415
  decide +kernel

theorem step245359 : Forces 13 101 12 [3,1,8,0,7,10,0,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step245360 : Forces 13 101 12 [3,1,8,0,7,10,0,5,0,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160763 : Forces 13 101 11 [3,1,8,0,7,10,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step245356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245357⟩, True.intro⟩, True.intro⟩, step245358⟩, True.intro⟩, step245359⟩, True.intro⟩, step245360⟩, True.intro⟩
  decide +kernel

theorem step160764 : Forces 13 101 11 [3,1,8,0,7,0,10,5,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step160765 : Forces 13 101 11 [3,1,8,0,7,0,0,5,10,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step160766 : Forces 13 101 11 [3,1,8,0,7,0,0,5,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step96080 : Forces 13 101 10 [3,1,8,0,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160762⟩, True.intro⟩, step160763⟩, step160764⟩, True.intro⟩, step160765⟩, True.intro⟩, step160766⟩, True.intro⟩
  decide +kernel

theorem step46836 : Forces 13 101 9 [3,1,8,0,7,0,0,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step96080
  decide +kernel

theorem step96081 : Forces 13 101 10 [3,1,0,8,7,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step96082 : Forces 13 101 10 [3,1,9,8,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step96083 : Forces 13 101 10 [3,1,0,8,7,9,0,5,0,6,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96084 : Forces 13 101 10 [3,1,0,8,7,0,9,5,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96085 : Forces 13 101 10 [3,1,0,8,7,0,0,5,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step96086 : Forces 13 101 10 [3,1,0,8,7,0,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step46837 : Forces 13 101 9 [3,1,0,8,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96082⟩, True.intro⟩, True.intro⟩, step96083⟩, step96084⟩, True.intro⟩, step96085⟩, True.intro⟩, step96086⟩, True.intro⟩
  decide +kernel

theorem step96087 : Forces 13 101 10 [3,1,0,0,7,8,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245361 : Forces 13 101 12 [3,1,9,0,7,8,0,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245362 : Forces 13 101 12 [3,1,9,11,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step341416 : Forces 13 101 13 [3,1,9,0,7,8,11,5,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step341417 : Forces 13 101 13 [3,1,9,12,7,8,11,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step341418 : Forces 13 101 13 [3,1,9,0,7,8,11,5,12,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step341419 : Forces 13 101 13 [3,1,9,0,7,8,11,5,0,6,12,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step245363 : Forces 13 101 12 [3,1,9,0,7,8,11,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step341416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step341417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341418⟩, True.intro⟩, step341419⟩, True.intro⟩
  decide +kernel

theorem step245364 : Forces 13 101 12 [3,1,9,0,7,8,0,5,11,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step245365 : Forces 13 101 12 [3,1,9,0,7,8,0,5,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step160767 : Forces 13 101 11 [3,1,9,0,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step245361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245362⟩, True.intro⟩, True.intro⟩, step245363⟩, True.intro⟩, step245364⟩, True.intro⟩, step245365⟩, True.intro⟩
  decide +kernel

theorem step96088 : Forces 13 101 10 [3,1,9,0,7,8,0,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step160767
  decide +kernel

theorem step96089 : Forces 13 101 10 [3,1,0,9,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step160768 : Forces 13 101 11 [3,1,0,0,7,8,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step160769 : Forces 13 101 11 [3,1,10,0,7,8,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160770 : Forces 13 101 11 [3,1,0,10,7,8,9,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step160771 : Forces 13 101 11 [3,1,0,0,7,8,9,5,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step245366 : Forces 13 101 12 [3,1,0,0,7,8,9,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step245367 : Forces 13 101 12 [3,1,11,0,7,8,9,5,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step245368 : Forces 13 101 12 [3,1,0,11,7,8,9,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step245369 : Forces 13 101 12 [3,1,0,0,7,8,9,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160772 : Forces 13 101 11 [3,1,0,0,7,8,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step245366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245367⟩, step245368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96090 : Forces 13 101 10 [3,1,0,0,7,8,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160769⟩, step160770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160771⟩, True.intro⟩, step160772⟩, True.intro⟩
  decide +kernel

theorem step96091 : Forces 13 101 10 [3,1,0,0,7,8,0,5,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step96092 : Forces 13 101 10 [3,1,0,0,7,8,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step46838 : Forces 13 101 9 [3,1,0,0,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96088⟩, step96089⟩, True.intro⟩, True.intro⟩, step96090⟩, True.intro⟩, step96091⟩, True.intro⟩, step96092⟩, True.intro⟩
  decide +kernel

theorem step96093 : Forces 13 101 10 [3,1,0,0,7,0,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96094 : Forces 13 101 10 [3,1,9,0,7,0,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step96095 : Forces 13 101 10 [3,1,0,9,7,0,8,5,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step160773 : Forces 13 101 11 [3,1,0,0,7,9,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step160774 : Forces 13 101 11 [3,1,10,0,7,9,8,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41852082102),(1,p 0x3262d454a4a04a4e2c420c2104),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step160775 : Forces 13 101 11 [3,1,0,10,7,9,8,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step160776 : Forces 13 101 11 [3,1,0,0,7,9,8,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step160777 : Forces 13 101 11 [3,1,0,0,7,9,8,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step96096 : Forces 13 101 10 [3,1,0,0,7,9,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160774⟩, step160775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160776⟩, True.intro⟩, step160777⟩, True.intro⟩
  decide +kernel

theorem step96097 : Forces 13 101 10 [3,1,0,0,7,0,8,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step160778 : Forces 13 101 11 [3,1,0,0,7,0,8,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160779 : Forces 13 101 11 [3,1,10,0,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160780 : Forces 13 101 11 [3,1,0,10,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160781 : Forces 13 101 11 [3,1,0,0,7,10,8,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160782 : Forces 13 101 11 [3,1,0,0,7,0,8,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96098 : Forces 13 101 10 [3,1,0,0,7,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step160778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160779⟩, step160780⟩, True.intro⟩, step160781⟩, True.intro⟩, True.intro⟩, step160782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46839 : Forces 13 101 9 [3,1,0,0,7,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96094⟩, step96095⟩, True.intro⟩, step96096⟩, True.intro⟩, True.intro⟩, step96097⟩, True.intro⟩, step96098⟩, True.intro⟩
  decide +kernel

theorem step46840 : Forces 13 101 9 [3,1,0,0,7,0,0,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96099 : Forces 13 101 10 [3,1,0,0,7,0,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step96100 : Forces 13 101 10 [3,1,9,0,7,0,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96101 : Forces 13 101 10 [3,1,0,9,7,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step96102 : Forces 13 101 10 [3,1,0,0,7,9,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step96103 : Forces 13 101 10 [3,1,0,0,7,0,9,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step96104 : Forces 13 101 10 [3,1,0,0,7,0,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step46841 : Forces 13 101 9 [3,1,0,0,7,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step96099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96100⟩, step96101⟩, True.intro⟩, step96102⟩, step96103⟩, True.intro⟩, step96104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20446 : Forces 13 101 8 [3,1,0,0,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step46835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46836⟩, step46837⟩, True.intro⟩, step46838⟩, step46839⟩, True.intro⟩, step46840⟩, True.intro⟩, step46841⟩, True.intro⟩
  decide +kernel

theorem step46842 : Forces 13 101 9 [3,1,0,0,0,7,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46843 : Forces 13 101 9 [3,1,8,0,0,7,0,5,0,6,0,2] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a0890730d2c420c2104),(1,p 0x294a)] ?_
  decide +kernel

theorem step96105 : Forces 13 101 10 [3,1,0,8,0,7,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96106 : Forces 13 101 10 [3,1,9,8,0,7,0,5,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96107 : Forces 13 101 10 [3,1,0,8,9,7,0,5,0,6,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step160783 : Forces 13 101 11 [3,1,0,8,0,7,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160784 : Forces 13 101 11 [3,1,10,8,0,7,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160785 : Forces 13 101 11 [3,1,0,8,10,7,9,5,0,6,0,2] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step160786 : Forces 13 101 11 [3,1,0,8,0,7,9,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step160787 : Forces 13 101 11 [3,1,0,8,0,7,9,5,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step96108 : Forces 13 101 10 [3,1,0,8,0,7,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160784⟩, True.intro⟩, step160785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160786⟩, True.intro⟩, step160787⟩, True.intro⟩
  decide +kernel

theorem step96109 : Forces 13 101 10 [3,1,0,8,0,7,0,5,9,6,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160788 : Forces 13 101 11 [3,1,0,8,0,7,0,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160789 : Forces 13 101 11 [3,1,10,8,0,7,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160790 : Forces 13 101 11 [3,1,0,8,10,7,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160791 : Forces 13 101 11 [3,1,0,8,0,7,10,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step160792 : Forces 13 101 11 [3,1,0,8,0,7,0,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96110 : Forces 13 101 10 [3,1,0,8,0,7,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step160788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160789⟩, True.intro⟩, step160790⟩, True.intro⟩, step160791⟩, True.intro⟩, step160792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46844 : Forces 13 101 9 [3,1,0,8,0,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96106⟩, True.intro⟩, step96107⟩, True.intro⟩, step96108⟩, True.intro⟩, step96109⟩, True.intro⟩, step96110⟩, True.intro⟩
  decide +kernel

theorem step96111 : Forces 13 101 10 [3,1,0,0,8,7,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245370 : Forces 13 101 12 [3,1,9,0,8,7,0,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245371 : Forces 13 101 12 [3,1,9,11,8,7,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step245372 : Forces 13 101 12 [3,1,9,0,8,7,11,5,0,6,0,2] [] Required := by
  refine priced 4 [(1,p 0x19316a2a52502c420c2104)] ?_
  decide +kernel

theorem step245373 : Forces 13 101 12 [3,1,9,0,8,7,0,5,11,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step245374 : Forces 13 101 12 [3,1,9,0,8,7,0,5,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step160793 : Forces 13 101 11 [3,1,9,0,8,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step245370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245371⟩, True.intro⟩, True.intro⟩, step245372⟩, True.intro⟩, step245373⟩, True.intro⟩, step245374⟩, True.intro⟩
  decide +kernel

theorem step96112 : Forces 13 101 10 [3,1,9,0,8,7,0,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step160793
  decide +kernel

theorem step96113 : Forces 13 101 10 [3,1,0,9,8,7,0,5,0,6,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96114 : Forces 13 101 10 [3,1,0,0,8,7,9,5,0,6,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96115 : Forces 13 101 10 [3,1,0,0,8,7,0,5,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step96116 : Forces 13 101 10 [3,1,0,0,8,7,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step46845 : Forces 13 101 9 [3,1,0,0,8,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96112⟩, step96113⟩, True.intro⟩, True.intro⟩, step96114⟩, True.intro⟩, step96115⟩, True.intro⟩, step96116⟩, True.intro⟩
  decide +kernel

theorem step96117 : Forces 13 101 10 [3,1,0,0,0,7,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96118 : Forces 13 101 10 [3,1,9,0,0,7,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step160794 : Forces 13 101 11 [3,1,0,9,0,7,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160795 : Forces 13 101 11 [3,1,10,9,0,7,8,5,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step160796 : Forces 13 101 11 [3,1,0,9,10,7,8,5,0,6,0,2] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step160797 : Forces 13 101 11 [3,1,0,9,0,7,8,5,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step245375 : Forces 13 101 12 [3,1,0,9,0,7,8,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step245376 : Forces 13 101 12 [3,1,11,9,0,7,8,5,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step245377 : Forces 13 101 12 [3,1,0,9,11,7,8,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step245378 : Forces 13 101 12 [3,1,0,9,0,7,8,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160798 : Forces 13 101 11 [3,1,0,9,0,7,8,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step245375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245376⟩, True.intro⟩, step245377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96119 : Forces 13 101 10 [3,1,0,9,0,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160795⟩, True.intro⟩, step160796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160797⟩, True.intro⟩, step160798⟩, True.intro⟩
  decide +kernel

theorem step96120 : Forces 13 101 10 [3,1,0,0,9,7,8,5,0,6,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96121 : Forces 13 101 10 [3,1,0,0,0,7,8,5,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step96122 : Forces 13 101 10 [3,1,0,0,0,7,8,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step46846 : Forces 13 101 9 [3,1,0,0,0,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96118⟩, step96119⟩, step96120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96121⟩, True.intro⟩, step96122⟩, True.intro⟩
  decide +kernel

theorem step46847 : Forces 13 101 9 [3,1,0,0,0,7,0,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96123 : Forces 13 101 10 [3,1,0,0,0,7,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96124 : Forces 13 101 10 [3,1,9,0,0,7,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245379 : Forces 13 101 12 [3,1,0,9,0,7,0,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245380 : Forces 13 101 12 [3,1,11,9,0,7,0,5,0,6,8,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step341420 : Forces 13 101 13 [3,1,0,9,11,7,0,5,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341421 : Forces 13 101 13 [3,1,12,9,11,7,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step399987 : Forces 13 101 14 [3,1,0,9,11,7,12,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399988 : Forces 13 101 14 [3,1,13,9,11,7,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step399989 : Forces 13 101 14 [3,1,0,9,11,7,12,5,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step341422 : Forces 13 101 13 [3,1,0,9,11,7,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step399987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341423 : Forces 13 101 13 [3,1,0,9,11,7,0,5,12,6,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step245381 : Forces 13 101 12 [3,1,0,9,11,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step341420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341422⟩, True.intro⟩, step341423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245382 : Forces 13 101 12 [3,1,0,9,0,7,11,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step245383 : Forces 13 101 12 [3,1,0,9,0,7,0,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step160799 : Forces 13 101 11 [3,1,0,9,0,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step245379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245380⟩, True.intro⟩, step245381⟩, True.intro⟩, step245382⟩, True.intro⟩, step245383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96125 : Forces 13 101 10 [3,1,0,9,0,7,0,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160799
  decide +kernel

theorem step96126 : Forces 13 101 10 [3,1,0,0,9,7,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step96127 : Forces 13 101 10 [3,1,0,0,0,7,9,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step96128 : Forces 13 101 10 [3,1,0,0,0,7,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step46848 : Forces 13 101 9 [3,1,0,0,0,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step96123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96124⟩, step96125⟩, step96126⟩, True.intro⟩, step96127⟩, True.intro⟩, step96128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20447 : Forces 13 101 8 [3,1,0,0,0,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step46842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46843⟩, step46844⟩, step46845⟩, True.intro⟩, step46846⟩, True.intro⟩, step46847⟩, True.intro⟩, step46848⟩, True.intro⟩
  decide +kernel

end Pure13L101
