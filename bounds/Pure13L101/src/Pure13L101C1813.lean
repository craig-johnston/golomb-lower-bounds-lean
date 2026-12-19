import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45179 : Forces 13 101 9 [2,1,0,6,0,0,7,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45180 : Forces 13 101 9 [2,1,8,6,0,0,7,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step45181 : Forces 13 101 9 [2,1,0,6,8,0,7,0,0,5,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step93173 : Forces 13 101 10 [2,1,0,6,0,8,7,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step93174 : Forces 13 101 10 [2,1,9,6,0,8,7,0,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step93175 : Forces 13 101 10 [2,1,0,6,9,8,7,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step93176 : Forces 13 101 10 [2,1,0,6,0,8,7,9,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step93177 : Forces 13 101 10 [2,1,0,6,0,8,7,0,9,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step156103 : Forces 13 101 11 [2,1,0,6,0,8,7,0,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156104 : Forces 13 101 11 [2,1,10,6,0,8,7,0,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156105 : Forces 13 101 11 [2,1,0,6,10,8,7,0,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step238035 : Forces 13 101 12 [2,1,0,6,0,8,7,10,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238036 : Forces 13 101 12 [2,1,11,6,0,8,7,10,0,5,9,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step238037 : Forces 13 101 12 [2,1,0,6,11,8,7,10,0,5,9,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238038 : Forces 13 101 12 [2,1,0,6,0,8,7,10,11,5,9,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step156106 : Forces 13 101 11 [2,1,0,6,0,8,7,10,0,5,9,4] [] Required := by
  refine splitGap ?_ step238035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238036⟩, True.intro⟩, step238037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156107 : Forces 13 101 11 [2,1,0,6,0,8,7,0,10,5,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93178 : Forces 13 101 10 [2,1,0,6,0,8,7,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step156103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156104⟩, True.intro⟩, step156105⟩, True.intro⟩, True.intro⟩, step156106⟩, step156107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45182 : Forces 13 101 9 [2,1,0,6,0,8,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step93173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93174⟩, True.intro⟩, step93175⟩, True.intro⟩, True.intro⟩, step93176⟩, step93177⟩, True.intro⟩, step93178⟩, True.intro⟩
  decide +kernel

theorem step93179 : Forces 13 101 10 [2,1,0,6,0,0,7,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step93180 : Forces 13 101 10 [2,1,9,6,0,0,7,8,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step93181 : Forces 13 101 10 [2,1,0,6,9,0,7,8,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step93182 : Forces 13 101 10 [2,1,0,6,0,9,7,8,0,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step93183 : Forces 13 101 10 [2,1,0,6,0,0,7,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step156108 : Forces 13 101 11 [2,1,0,6,0,0,7,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156109 : Forces 13 101 11 [2,1,10,6,0,0,7,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156110 : Forces 13 101 11 [2,1,0,6,10,0,7,8,0,5,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step238039 : Forces 13 101 12 [2,1,0,6,0,10,7,8,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238040 : Forces 13 101 12 [2,1,11,6,0,10,7,8,0,5,9,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step238041 : Forces 13 101 12 [2,1,0,6,11,10,7,8,0,5,9,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step238042 : Forces 13 101 12 [2,1,0,6,0,10,7,8,11,5,9,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step156111 : Forces 13 101 11 [2,1,0,6,0,10,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step238039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238040⟩, True.intro⟩, step238041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156112 : Forces 13 101 11 [2,1,0,6,0,0,7,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step93184 : Forces 13 101 10 [2,1,0,6,0,0,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step156108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156109⟩, True.intro⟩, step156110⟩, step156111⟩, True.intro⟩, True.intro⟩, step156112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45183 : Forces 13 101 9 [2,1,0,6,0,0,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93180⟩, True.intro⟩, step93181⟩, step93182⟩, True.intro⟩, True.intro⟩, step93183⟩, True.intro⟩, step93184⟩, True.intro⟩
  decide +kernel

theorem step45184 : Forces 13 101 9 [2,1,0,6,0,0,7,0,8,5,0,4] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d264a41c99e39482c518828c2),(371,p 0x64c5a862d254a41c89e394824418820c2),(740,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step93185 : Forces 13 101 10 [2,1,0,6,0,0,7,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93186 : Forces 13 101 10 [2,1,9,6,0,0,7,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93187 : Forces 13 101 10 [2,1,0,6,9,0,7,0,0,5,8,4] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step156113 : Forces 13 101 11 [2,1,0,6,0,9,7,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156114 : Forces 13 101 11 [2,1,10,6,0,9,7,0,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156115 : Forces 13 101 11 [2,1,0,6,10,9,7,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step156116 : Forces 13 101 11 [2,1,0,6,0,9,7,10,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156117 : Forces 13 101 11 [2,1,0,6,0,9,7,0,10,5,8,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step93188 : Forces 13 101 10 [2,1,0,6,0,9,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156114⟩, True.intro⟩, step156115⟩, True.intro⟩, True.intro⟩, step156116⟩, step156117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156118 : Forces 13 101 11 [2,1,0,6,0,0,7,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156119 : Forces 13 101 11 [2,1,10,6,0,0,7,9,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156120 : Forces 13 101 11 [2,1,0,6,10,0,7,9,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156121 : Forces 13 101 11 [2,1,0,6,0,10,7,9,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156122 : Forces 13 101 11 [2,1,0,6,0,0,7,9,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step93189 : Forces 13 101 10 [2,1,0,6,0,0,7,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step156118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156119⟩, True.intro⟩, step156120⟩, step156121⟩, True.intro⟩, True.intro⟩, step156122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93190 : Forces 13 101 10 [2,1,0,6,0,0,7,0,9,5,8,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45185 : Forces 13 101 9 [2,1,0,6,0,0,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step93185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93186⟩, True.intro⟩, step93187⟩, step93188⟩, True.intro⟩, step93189⟩, step93190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19988 : Forces 13 101 8 [2,1,0,6,0,0,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45180⟩, True.intro⟩, step45181⟩, step45182⟩, True.intro⟩, step45183⟩, step45184⟩, True.intro⟩, step45185⟩, True.intro⟩
  decide +kernel

theorem step45186 : Forces 13 101 9 [2,1,0,6,0,0,0,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45187 : Forces 13 101 9 [2,1,8,6,0,0,0,7,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step45188 : Forces 13 101 9 [2,1,0,6,8,0,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93191 : Forces 13 101 10 [2,1,0,6,0,8,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93192 : Forces 13 101 10 [2,1,9,6,0,8,0,7,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a099273111ca40a51852882942),(1,p 0x64c5a8c92941320e61e3148),(1,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step93193 : Forces 13 101 10 [2,1,0,6,9,8,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93194 : Forces 13 101 10 [2,1,0,6,0,8,9,7,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(208,p 0x19316a32525025271e314824418820c2),(625,p 0xc98b51729281e314824418820c2)] ?_
  decide +kernel

theorem step93195 : Forces 13 101 10 [2,1,0,6,0,8,0,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156123 : Forces 13 101 11 [2,1,0,6,0,8,0,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156124 : Forces 13 101 11 [2,1,10,6,0,8,0,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156125 : Forces 13 101 11 [2,1,0,6,10,8,0,7,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step156126 : Forces 13 101 11 [2,1,0,6,0,8,10,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step156127 : Forces 13 101 11 [2,1,0,6,0,8,0,7,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93196 : Forces 13 101 10 [2,1,0,6,0,8,0,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step156123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156124⟩, True.intro⟩, step156125⟩, True.intro⟩, step156126⟩, True.intro⟩, step156127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45189 : Forces 13 101 9 [2,1,0,6,0,8,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93192⟩, True.intro⟩, step93193⟩, True.intro⟩, step93194⟩, True.intro⟩, step93195⟩, True.intro⟩, step93196⟩, True.intro⟩
  decide +kernel

theorem step93197 : Forces 13 101 10 [2,1,0,6,0,0,8,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step93198 : Forces 13 101 10 [2,1,9,6,0,0,8,7,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step93199 : Forces 13 101 10 [2,1,0,6,9,0,8,7,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step93200 : Forces 13 101 10 [2,1,0,6,0,9,8,7,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93201 : Forces 13 101 10 [2,1,0,6,0,0,8,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step156128 : Forces 13 101 11 [2,1,0,6,0,0,8,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156129 : Forces 13 101 11 [2,1,10,6,0,0,8,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156130 : Forces 13 101 11 [2,1,0,6,10,0,8,7,0,5,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step156131 : Forces 13 101 11 [2,1,0,6,0,10,8,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step156132 : Forces 13 101 11 [2,1,0,6,0,0,8,7,10,5,9,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93202 : Forces 13 101 10 [2,1,0,6,0,0,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step156128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156129⟩, True.intro⟩, step156130⟩, step156131⟩, True.intro⟩, True.intro⟩, step156132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45190 : Forces 13 101 9 [2,1,0,6,0,0,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93198⟩, True.intro⟩, step93199⟩, step93200⟩, True.intro⟩, True.intro⟩, step93201⟩, True.intro⟩, step93202⟩, True.intro⟩
  decide +kernel

theorem step45191 : Forces 13 101 9 [2,1,0,6,0,0,0,7,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step93203 : Forces 13 101 10 [2,1,0,6,0,0,0,7,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93204 : Forces 13 101 10 [2,1,9,6,0,0,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93205 : Forces 13 101 10 [2,1,0,6,9,0,0,7,0,5,8,4] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831439882c518828c2),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step156133 : Forces 13 101 11 [2,1,0,6,0,9,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156134 : Forces 13 101 11 [2,1,10,6,0,9,0,7,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step238043 : Forces 13 101 12 [2,1,0,6,10,9,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238044 : Forces 13 101 12 [2,1,11,6,10,9,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429084 : Forces 13 101 15 [2,1,0,6,10,9,11,7,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429085 : Forces 13 101 15 [2,1,14,6,10,9,11,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429086 : Forces 13 101 15 [2,1,0,6,10,9,11,7,14,5,8,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step395982 : Forces 13 101 14 [2,1,0,6,10,9,11,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step429084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333374 : Forces 13 101 13 [2,1,0,6,10,9,11,7,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step395982
  decide +kernel

theorem step238045 : Forces 13 101 12 [2,1,0,6,10,9,11,7,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333374
  decide +kernel

theorem step238046 : Forces 13 101 12 [2,1,0,6,10,9,0,7,11,5,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step156135 : Forces 13 101 11 [2,1,0,6,10,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step238043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238045⟩, True.intro⟩, step238046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156136 : Forces 13 101 11 [2,1,0,6,0,9,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156137 : Forces 13 101 11 [2,1,0,6,0,9,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93206 : Forces 13 101 10 [2,1,0,6,0,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156134⟩, True.intro⟩, step156135⟩, True.intro⟩, step156136⟩, True.intro⟩, step156137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156138 : Forces 13 101 11 [2,1,0,6,0,0,9,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156139 : Forces 13 101 11 [2,1,10,6,0,0,9,7,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156140 : Forces 13 101 11 [2,1,0,6,10,0,9,7,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step238047 : Forces 13 101 12 [2,1,0,6,0,10,9,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238048 : Forces 13 101 12 [2,1,11,6,0,10,9,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238049 : Forces 13 101 12 [2,1,0,6,11,10,9,7,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238050 : Forces 13 101 12 [2,1,0,6,0,10,9,7,11,5,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step156141 : Forces 13 101 11 [2,1,0,6,0,10,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step238047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238048⟩, True.intro⟩, step238049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156142 : Forces 13 101 11 [2,1,0,6,0,0,9,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93207 : Forces 13 101 10 [2,1,0,6,0,0,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156139⟩, True.intro⟩, step156140⟩, step156141⟩, True.intro⟩, True.intro⟩, step156142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93208 : Forces 13 101 10 [2,1,0,6,0,0,0,7,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45192 : Forces 13 101 9 [2,1,0,6,0,0,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step93203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93204⟩, True.intro⟩, step93205⟩, step93206⟩, step93207⟩, True.intro⟩, step93208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19989 : Forces 13 101 8 [2,1,0,6,0,0,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step45186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45187⟩, True.intro⟩, step45188⟩, step45189⟩, step45190⟩, True.intro⟩, step45191⟩, True.intro⟩, step45192⟩, True.intro⟩
  decide +kernel

theorem step19990 : Forces 13 101 8 [2,1,0,6,0,0,0,0,7,5,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4caa89e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45193 : Forces 13 101 9 [2,1,0,6,0,0,0,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step45194 : Forces 13 101 9 [2,1,8,6,0,0,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step45195 : Forces 13 101 9 [2,1,0,6,8,0,0,0,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x195d344831439882c518828c2),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step93209 : Forces 13 101 10 [2,1,0,6,0,8,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93210 : Forces 13 101 10 [2,1,9,6,0,8,0,0,0,5,7,4] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step156143 : Forces 13 101 11 [2,1,0,6,9,8,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step156144 : Forces 13 101 11 [2,1,10,6,9,8,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156145 : Forces 13 101 11 [2,1,0,6,9,8,10,0,0,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1954841c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step395983 : Forces 13 101 14 [2,1,0,6,9,8,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395984 : Forces 13 101 14 [2,1,13,6,9,8,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step395985 : Forces 13 101 14 [2,1,0,6,9,8,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step395986 : Forces 13 101 14 [2,1,0,6,9,8,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333375 : Forces 13 101 13 [2,1,0,6,9,8,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step395983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395985⟩, True.intro⟩, step395986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238051 : Forces 13 101 12 [2,1,0,6,9,8,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333375
  decide +kernel

theorem step156146 : Forces 13 101 11 [2,1,0,6,9,8,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238051
  decide +kernel

theorem step156147 : Forces 13 101 11 [2,1,0,6,9,8,0,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step93211 : Forces 13 101 10 [2,1,0,6,9,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156145⟩, step156146⟩, step156147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156148 : Forces 13 101 11 [2,1,0,6,0,8,9,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156149 : Forces 13 101 11 [2,1,10,6,0,8,9,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156150 : Forces 13 101 11 [2,1,0,6,10,8,9,0,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step395987 : Forces 13 101 14 [2,1,0,6,0,8,9,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395988 : Forces 13 101 14 [2,1,13,6,0,8,9,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step395989 : Forces 13 101 14 [2,1,0,6,13,8,9,10,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395990 : Forces 13 101 14 [2,1,0,6,0,8,9,10,13,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step333376 : Forces 13 101 13 [2,1,0,6,0,8,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step395987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395988⟩, True.intro⟩, step395989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238052 : Forces 13 101 12 [2,1,0,6,0,8,9,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333376
  decide +kernel

theorem step156151 : Forces 13 101 11 [2,1,0,6,0,8,9,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238052
  decide +kernel

theorem step156152 : Forces 13 101 11 [2,1,0,6,0,8,9,0,10,5,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step93212 : Forces 13 101 10 [2,1,0,6,0,8,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156149⟩, True.intro⟩, step156150⟩, True.intro⟩, True.intro⟩, step156151⟩, step156152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156153 : Forces 13 101 11 [2,1,0,6,0,8,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156154 : Forces 13 101 11 [2,1,10,6,0,8,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156155 : Forces 13 101 11 [2,1,0,6,10,8,0,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step395991 : Forces 13 101 14 [2,1,0,6,0,8,10,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395992 : Forces 13 101 14 [2,1,13,6,0,8,10,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step395993 : Forces 13 101 14 [2,1,0,6,13,8,10,9,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395994 : Forces 13 101 14 [2,1,0,6,0,8,10,9,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step333377 : Forces 13 101 13 [2,1,0,6,0,8,10,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step395991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395992⟩, True.intro⟩, step395993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238053 : Forces 13 101 12 [2,1,0,6,0,8,10,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333377
  decide +kernel

theorem step156156 : Forces 13 101 11 [2,1,0,6,0,8,10,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238053
  decide +kernel

theorem step156157 : Forces 13 101 11 [2,1,0,6,0,8,0,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93213 : Forces 13 101 10 [2,1,0,6,0,8,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156154⟩, True.intro⟩, step156155⟩, True.intro⟩, step156156⟩, True.intro⟩, step156157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93214 : Forces 13 101 10 [2,1,0,6,0,8,0,0,9,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45196 : Forces 13 101 9 [2,1,0,6,0,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93210⟩, True.intro⟩, step93211⟩, True.intro⟩, step93212⟩, step93213⟩, step93214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93215 : Forces 13 101 10 [2,1,0,6,0,0,8,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93216 : Forces 13 101 10 [2,1,9,6,0,0,8,0,0,5,7,4] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step156158 : Forces 13 101 11 [2,1,0,6,9,0,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156159 : Forces 13 101 11 [2,1,10,6,9,0,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step395995 : Forces 13 101 14 [2,1,0,6,9,10,8,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step395996 : Forces 13 101 14 [2,1,13,6,9,10,8,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429087 : Forces 13 101 15 [2,1,0,6,9,10,8,13,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429088 : Forces 13 101 15 [2,1,14,6,9,10,8,13,0,5,7,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step429089 : Forces 13 101 15 [2,1,0,6,9,10,8,13,14,5,7,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step395997 : Forces 13 101 14 [2,1,0,6,9,10,8,13,0,5,7,4] [] Required := by
  refine splitGap ?_ step429087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395998 : Forces 13 101 14 [2,1,0,6,9,10,8,0,13,5,7,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step333378 : Forces 13 101 13 [2,1,0,6,9,10,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step395995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395997⟩, step395998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238054 : Forces 13 101 12 [2,1,0,6,9,10,8,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333378
  decide +kernel

theorem step156160 : Forces 13 101 11 [2,1,0,6,9,10,8,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238054
  decide +kernel

theorem step156161 : Forces 13 101 11 [2,1,0,6,9,0,8,10,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step156162 : Forces 13 101 11 [2,1,0,6,9,0,8,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step93217 : Forces 13 101 10 [2,1,0,6,9,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156159⟩, True.intro⟩, True.intro⟩, step156160⟩, True.intro⟩, step156161⟩, step156162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156163 : Forces 13 101 11 [2,1,0,6,0,9,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156164 : Forces 13 101 11 [2,1,10,6,0,9,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156165 : Forces 13 101 11 [2,1,0,6,10,9,8,0,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step395999 : Forces 13 101 14 [2,1,0,6,0,9,8,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396000 : Forces 13 101 14 [2,1,13,6,0,9,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429090 : Forces 13 101 15 [2,1,0,6,13,9,8,10,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429091 : Forces 13 101 15 [2,1,14,6,13,9,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step429092 : Forces 13 101 15 [2,1,0,6,13,9,8,10,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step396001 : Forces 13 101 14 [2,1,0,6,13,9,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step429090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396002 : Forces 13 101 14 [2,1,0,6,0,9,8,10,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step333379 : Forces 13 101 13 [2,1,0,6,0,9,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step395999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396000⟩, True.intro⟩, step396001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238055 : Forces 13 101 12 [2,1,0,6,0,9,8,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333379
  decide +kernel

theorem step156166 : Forces 13 101 11 [2,1,0,6,0,9,8,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238055
  decide +kernel

theorem step156167 : Forces 13 101 11 [2,1,0,6,0,9,8,0,10,5,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step93218 : Forces 13 101 10 [2,1,0,6,0,9,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156164⟩, True.intro⟩, step156165⟩, True.intro⟩, True.intro⟩, step156166⟩, step156167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156168 : Forces 13 101 11 [2,1,0,6,0,0,8,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156169 : Forces 13 101 11 [2,1,10,6,0,0,8,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156170 : Forces 13 101 11 [2,1,0,6,10,0,8,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step396003 : Forces 13 101 14 [2,1,0,6,0,10,8,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396004 : Forces 13 101 14 [2,1,13,6,0,10,8,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429093 : Forces 13 101 15 [2,1,0,6,13,10,8,9,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429094 : Forces 13 101 15 [2,1,14,6,13,10,8,9,0,5,7,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429095 : Forces 13 101 15 [2,1,0,6,13,10,8,9,14,5,7,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step396005 : Forces 13 101 14 [2,1,0,6,13,10,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step429093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396006 : Forces 13 101 14 [2,1,0,6,0,10,8,9,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step333380 : Forces 13 101 13 [2,1,0,6,0,10,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step396003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396004⟩, True.intro⟩, step396005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238056 : Forces 13 101 12 [2,1,0,6,0,10,8,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333380
  decide +kernel

theorem step156171 : Forces 13 101 11 [2,1,0,6,0,10,8,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238056
  decide +kernel

theorem step156172 : Forces 13 101 11 [2,1,0,6,0,0,8,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step93219 : Forces 13 101 10 [2,1,0,6,0,0,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156169⟩, True.intro⟩, step156170⟩, step156171⟩, True.intro⟩, True.intro⟩, step156172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93220 : Forces 13 101 10 [2,1,0,6,0,0,8,0,9,5,7,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45197 : Forces 13 101 9 [2,1,0,6,0,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93216⟩, True.intro⟩, step93217⟩, step93218⟩, True.intro⟩, step93219⟩, step93220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93221 : Forces 13 101 10 [2,1,0,6,0,0,0,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93222 : Forces 13 101 10 [2,1,9,6,0,0,0,8,0,5,7,4] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step93223 : Forces 13 101 10 [2,1,0,6,9,0,0,8,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step156173 : Forces 13 101 11 [2,1,0,6,0,9,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156174 : Forces 13 101 11 [2,1,10,6,0,9,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156175 : Forces 13 101 11 [2,1,0,6,10,9,0,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step396007 : Forces 13 101 14 [2,1,0,6,0,9,10,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396008 : Forces 13 101 14 [2,1,13,6,0,9,10,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396009 : Forces 13 101 14 [2,1,0,6,13,9,10,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396010 : Forces 13 101 14 [2,1,0,6,0,9,10,8,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step333381 : Forces 13 101 13 [2,1,0,6,0,9,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396008⟩, True.intro⟩, step396009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238057 : Forces 13 101 12 [2,1,0,6,0,9,10,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333381
  decide +kernel

theorem step156176 : Forces 13 101 11 [2,1,0,6,0,9,10,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238057
  decide +kernel

theorem step156177 : Forces 13 101 11 [2,1,0,6,0,9,0,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93224 : Forces 13 101 10 [2,1,0,6,0,9,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156174⟩, True.intro⟩, step156175⟩, True.intro⟩, step156176⟩, True.intro⟩, step156177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156178 : Forces 13 101 11 [2,1,0,6,0,0,9,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156179 : Forces 13 101 11 [2,1,10,6,0,0,9,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156180 : Forces 13 101 11 [2,1,0,6,10,0,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step396011 : Forces 13 101 14 [2,1,0,6,0,10,9,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396012 : Forces 13 101 14 [2,1,13,6,0,10,9,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396013 : Forces 13 101 14 [2,1,0,6,13,10,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396014 : Forces 13 101 14 [2,1,0,6,0,10,9,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333382 : Forces 13 101 13 [2,1,0,6,0,10,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396012⟩, True.intro⟩, step396013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238058 : Forces 13 101 12 [2,1,0,6,0,10,9,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333382
  decide +kernel

theorem step156181 : Forces 13 101 11 [2,1,0,6,0,10,9,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238058
  decide +kernel

theorem step156182 : Forces 13 101 11 [2,1,0,6,0,0,9,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step93225 : Forces 13 101 10 [2,1,0,6,0,0,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156179⟩, True.intro⟩, step156180⟩, step156181⟩, True.intro⟩, True.intro⟩, step156182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93226 : Forces 13 101 10 [2,1,0,6,0,0,0,8,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45198 : Forces 13 101 9 [2,1,0,6,0,0,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step93221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93222⟩, True.intro⟩, step93223⟩, step93224⟩, step93225⟩, True.intro⟩, step93226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45199 : Forces 13 101 9 [2,1,0,6,0,0,0,0,8,5,7,4] [] Required := by
  refine priced 9999 [(690,p 0xcaa99e39482c518828c2),(344,p 0xaa689e394824418820c2),(345,p 0x9a279e314824418818c2)] ?_
  decide +kernel

theorem step19991 : Forces 13 101 8 [2,1,0,6,0,0,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step45193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45194⟩, True.intro⟩, step45195⟩, step45196⟩, step45197⟩, step45198⟩, step45199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
