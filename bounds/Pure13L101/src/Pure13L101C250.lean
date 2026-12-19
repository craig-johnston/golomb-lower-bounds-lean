import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25432 : Forces 13 101 9 [1,5,0,2,0,7,0,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25433 : Forces 13 101 9 [1,5,8,2,0,7,0,0,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step25434 : Forces 13 101 9 [1,5,0,2,8,7,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8cb2a92730839441c834618830c2),(176,p 0x64c5a8cb2a92730839439c834618830c2),(175,p 0x64c5a8caa990730839439c82c518828c2),(527,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step56262 : Forces 13 101 10 [1,5,0,2,0,7,8,0,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step56263 : Forces 13 101 10 [1,5,9,2,0,7,8,0,0,4,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step56264 : Forces 13 101 10 [1,5,0,2,9,7,8,0,0,4,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step108184 : Forces 13 101 11 [1,5,0,2,0,7,8,9,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step108185 : Forces 13 101 11 [1,5,10,2,0,7,8,9,0,4,0,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step108186 : Forces 13 101 11 [1,5,0,2,10,7,8,9,0,4,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step108187 : Forces 13 101 11 [1,5,0,2,0,7,8,9,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step108188 : Forces 13 101 11 [1,5,0,2,0,7,8,9,0,4,10,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56265 : Forces 13 101 10 [1,5,0,2,0,7,8,9,0,4,0,3] [] Required := by
  refine splitGap ?_ step108184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108185⟩, True.intro⟩, step108186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108187⟩, True.intro⟩, step108188⟩, True.intro⟩
  decide +kernel

theorem step56266 : Forces 13 101 10 [1,5,0,2,0,7,8,0,9,4,0,3] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108189 : Forces 13 101 11 [1,5,0,2,0,7,8,0,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108190 : Forces 13 101 11 [1,5,10,2,0,7,8,0,0,4,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108191 : Forces 13 101 11 [1,5,0,2,10,7,8,0,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174664 : Forces 13 101 12 [1,5,0,2,0,7,8,10,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174665 : Forces 13 101 12 [1,5,11,2,0,7,8,10,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174666 : Forces 13 101 12 [1,5,0,2,11,7,8,10,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174667 : Forces 13 101 12 [1,5,0,2,0,7,8,10,11,4,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step108192 : Forces 13 101 11 [1,5,0,2,0,7,8,10,0,4,9,3] [] Required := by
  refine splitGap ?_ step174664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174665⟩, True.intro⟩, step174666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108193 : Forces 13 101 11 [1,5,0,2,0,7,8,0,10,4,9,3] [] Required := by
  refine priced 10003 [(196,p 0x32620e25061e39482c518828c2),(196,p 0x2e520e25061e39482c418820c2),(981,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step56267 : Forces 13 101 10 [1,5,0,2,0,7,8,0,0,4,9,3] [] Required := by
  refine splitGap ?_ step108189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108190⟩, True.intro⟩, step108191⟩, True.intro⟩, True.intro⟩, step108192⟩, step108193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25435 : Forces 13 101 9 [1,5,0,2,0,7,8,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step56262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56263⟩, True.intro⟩, step56264⟩, True.intro⟩, True.intro⟩, step56265⟩, step56266⟩, True.intro⟩, step56267⟩, True.intro⟩
  decide +kernel

theorem step56268 : Forces 13 101 10 [1,5,0,2,0,7,0,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56269 : Forces 13 101 10 [1,5,9,2,0,7,0,8,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step56270 : Forces 13 101 10 [1,5,0,2,9,7,0,8,0,4,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step108194 : Forces 13 101 11 [1,5,0,2,0,7,9,8,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step108195 : Forces 13 101 11 [1,5,10,2,0,7,9,8,0,4,0,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step108196 : Forces 13 101 11 [1,5,0,2,10,7,9,8,0,4,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step108197 : Forces 13 101 11 [1,5,0,2,0,7,9,8,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step108198 : Forces 13 101 11 [1,5,0,2,0,7,9,8,0,4,10,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56271 : Forces 13 101 10 [1,5,0,2,0,7,9,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step108194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108195⟩, True.intro⟩, step108196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108197⟩, True.intro⟩, step108198⟩, True.intro⟩
  decide +kernel

theorem step56272 : Forces 13 101 10 [1,5,0,2,0,7,0,8,9,4,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step108199 : Forces 13 101 11 [1,5,0,2,0,7,0,8,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108200 : Forces 13 101 11 [1,5,10,2,0,7,0,8,0,4,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108201 : Forces 13 101 11 [1,5,0,2,10,7,0,8,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174668 : Forces 13 101 12 [1,5,0,2,0,7,10,8,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174669 : Forces 13 101 12 [1,5,11,2,0,7,10,8,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174670 : Forces 13 101 12 [1,5,0,2,11,7,10,8,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174671 : Forces 13 101 12 [1,5,0,2,0,7,10,8,11,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step108202 : Forces 13 101 11 [1,5,0,2,0,7,10,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step174668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174669⟩, True.intro⟩, step174670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108203 : Forces 13 101 11 [1,5,0,2,0,7,0,8,10,4,9,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56273 : Forces 13 101 10 [1,5,0,2,0,7,0,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step108199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108200⟩, True.intro⟩, step108201⟩, True.intro⟩, step108202⟩, True.intro⟩, step108203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25436 : Forces 13 101 9 [1,5,0,2,0,7,0,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step56268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56269⟩, True.intro⟩, step56270⟩, True.intro⟩, step56271⟩, True.intro⟩, step56272⟩, True.intro⟩, step56273⟩, True.intro⟩
  decide +kernel

theorem step25437 : Forces 13 101 9 [1,5,0,2,0,7,0,0,8,4,0,3] [] Required := by
  refine priced 10002 [(84,p 0x64c5a862d265728e622414834518828c2),(336,p 0x64c5a862d265524e61e394834518828c2),(84,p 0x64c5a862d265524e61e39482c418820c2),(84,p 0x64c5a862d25d320e61e39482c418820c2),(588,p 0x64c5a862d255320e61e39482c418820c2),(85,p 0x64c5a862d255320e61a314824418820c2)] ?_
  decide +kernel

theorem step56274 : Forces 13 101 10 [1,5,0,2,0,7,0,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56275 : Forces 13 101 10 [1,5,9,2,0,7,0,0,0,4,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56276 : Forces 13 101 10 [1,5,0,2,9,7,0,0,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108204 : Forces 13 101 11 [1,5,0,2,0,7,9,0,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108205 : Forces 13 101 11 [1,5,10,2,0,7,9,0,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108206 : Forces 13 101 11 [1,5,0,2,10,7,9,0,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353228 : Forces 13 101 14 [1,5,0,2,0,7,9,10,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353229 : Forces 13 101 14 [1,5,13,2,0,7,9,10,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353230 : Forces 13 101 14 [1,5,0,2,13,7,9,10,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353231 : Forces 13 101 14 [1,5,0,2,0,7,9,10,13,4,8,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step262756 : Forces 13 101 13 [1,5,0,2,0,7,9,10,0,4,8,3] [] Required := by
  refine splitGap ?_ step353228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353229⟩, True.intro⟩, step353230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174672 : Forces 13 101 12 [1,5,0,2,0,7,9,10,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262756
  decide +kernel

theorem step108207 : Forces 13 101 11 [1,5,0,2,0,7,9,10,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174672
  decide +kernel

theorem step108208 : Forces 13 101 11 [1,5,0,2,0,7,9,0,10,4,8,3] [] Required := by
  refine priced 10003 [(196,p 0x32620e25061e39482c518828c2),(196,p 0x2e520e25061e39482c418820c2),(981,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step56277 : Forces 13 101 10 [1,5,0,2,0,7,9,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step108204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108205⟩, True.intro⟩, step108206⟩, True.intro⟩, True.intro⟩, step108207⟩, step108208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108209 : Forces 13 101 11 [1,5,0,2,0,7,0,9,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108210 : Forces 13 101 11 [1,5,10,2,0,7,0,9,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108211 : Forces 13 101 11 [1,5,0,2,10,7,0,9,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353232 : Forces 13 101 14 [1,5,0,2,0,7,10,9,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353233 : Forces 13 101 14 [1,5,13,2,0,7,10,9,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353234 : Forces 13 101 14 [1,5,0,2,13,7,10,9,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353235 : Forces 13 101 14 [1,5,0,2,0,7,10,9,13,4,8,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step262757 : Forces 13 101 13 [1,5,0,2,0,7,10,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step353232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353233⟩, True.intro⟩, step353234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174673 : Forces 13 101 12 [1,5,0,2,0,7,10,9,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262757
  decide +kernel

theorem step108212 : Forces 13 101 11 [1,5,0,2,0,7,10,9,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174673
  decide +kernel

theorem step108213 : Forces 13 101 11 [1,5,0,2,0,7,0,9,10,4,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56278 : Forces 13 101 10 [1,5,0,2,0,7,0,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step108209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108210⟩, True.intro⟩, step108211⟩, True.intro⟩, step108212⟩, True.intro⟩, step108213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56279 : Forces 13 101 10 [1,5,0,2,0,7,0,0,9,4,8,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25438 : Forces 13 101 9 [1,5,0,2,0,7,0,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step56274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56275⟩, True.intro⟩, step56276⟩, True.intro⟩, step56277⟩, step56278⟩, step56279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11536 : Forces 13 101 8 [1,5,0,2,0,7,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step25432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25433⟩, True.intro⟩, step25434⟩, True.intro⟩, step25435⟩, step25436⟩, step25437⟩, True.intro⟩, step25438⟩, True.intro⟩
  decide +kernel

theorem step25439 : Forces 13 101 9 [1,5,0,2,0,0,7,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25440 : Forces 13 101 9 [1,5,8,2,0,0,7,0,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step25441 : Forces 13 101 9 [1,5,0,2,8,0,7,0,0,4,0,3] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step56280 : Forces 13 101 10 [1,5,0,2,0,8,7,0,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step56281 : Forces 13 101 10 [1,5,9,2,0,8,7,0,0,4,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step56282 : Forces 13 101 10 [1,5,0,2,9,8,7,0,0,4,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step108214 : Forces 13 101 11 [1,5,0,2,0,8,7,9,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step108215 : Forces 13 101 11 [1,5,10,2,0,8,7,9,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step108216 : Forces 13 101 11 [1,5,0,2,10,8,7,9,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step108217 : Forces 13 101 11 [1,5,0,2,0,8,7,9,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step174674 : Forces 13 101 12 [1,5,0,2,0,8,7,9,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174675 : Forces 13 101 12 [1,5,11,2,0,8,7,9,0,4,10,3] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step174676 : Forces 13 101 12 [1,5,0,2,11,8,7,9,0,4,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step174677 : Forces 13 101 12 [1,5,0,2,0,8,7,9,11,4,10,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step108218 : Forces 13 101 11 [1,5,0,2,0,8,7,9,0,4,10,3] [] Required := by
  refine splitGap ?_ step174674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174675⟩, True.intro⟩, step174676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56283 : Forces 13 101 10 [1,5,0,2,0,8,7,9,0,4,0,3] [] Required := by
  refine splitGap ?_ step108214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108215⟩, True.intro⟩, step108216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108217⟩, True.intro⟩, step108218⟩, True.intro⟩
  decide +kernel

theorem step56284 : Forces 13 101 10 [1,5,0,2,0,8,7,0,9,4,0,3] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108219 : Forces 13 101 11 [1,5,0,2,0,8,7,0,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108220 : Forces 13 101 11 [1,5,10,2,0,8,7,0,0,4,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108221 : Forces 13 101 11 [1,5,0,2,10,8,7,0,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174678 : Forces 13 101 12 [1,5,0,2,0,8,7,10,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174679 : Forces 13 101 12 [1,5,11,2,0,8,7,10,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174680 : Forces 13 101 12 [1,5,0,2,11,8,7,10,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174681 : Forces 13 101 12 [1,5,0,2,0,8,7,10,11,4,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step108222 : Forces 13 101 11 [1,5,0,2,0,8,7,10,0,4,9,3] [] Required := by
  refine splitGap ?_ step174678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174679⟩, True.intro⟩, step174680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108223 : Forces 13 101 11 [1,5,0,2,0,8,7,0,10,4,9,3] [] Required := by
  refine priced 10003 [(196,p 0x32620e25061e39482c518828c2),(196,p 0x2e520e25061e39482c418820c2),(981,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step56285 : Forces 13 101 10 [1,5,0,2,0,8,7,0,0,4,9,3] [] Required := by
  refine splitGap ?_ step108219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108220⟩, True.intro⟩, step108221⟩, True.intro⟩, True.intro⟩, step108222⟩, step108223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25442 : Forces 13 101 9 [1,5,0,2,0,8,7,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step56280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56281⟩, True.intro⟩, step56282⟩, True.intro⟩, True.intro⟩, step56283⟩, step56284⟩, True.intro⟩, step56285⟩, True.intro⟩
  decide +kernel

theorem step56286 : Forces 13 101 10 [1,5,0,2,0,0,7,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56287 : Forces 13 101 10 [1,5,9,2,0,0,7,8,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step56288 : Forces 13 101 10 [1,5,0,2,9,0,7,8,0,4,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step108224 : Forces 13 101 11 [1,5,0,2,0,9,7,8,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step108225 : Forces 13 101 11 [1,5,10,2,0,9,7,8,0,4,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step108226 : Forces 13 101 11 [1,5,0,2,10,9,7,8,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step108227 : Forces 13 101 11 [1,5,0,2,0,9,7,8,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step174682 : Forces 13 101 12 [1,5,0,2,0,9,7,8,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174683 : Forces 13 101 12 [1,5,11,2,0,9,7,8,0,4,10,3] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step174684 : Forces 13 101 12 [1,5,0,2,11,9,7,8,0,4,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step174685 : Forces 13 101 12 [1,5,0,2,0,9,7,8,11,4,10,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step108228 : Forces 13 101 11 [1,5,0,2,0,9,7,8,0,4,10,3] [] Required := by
  refine splitGap ?_ step174682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174683⟩, True.intro⟩, step174684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56289 : Forces 13 101 10 [1,5,0,2,0,9,7,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step108224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108225⟩, True.intro⟩, step108226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108227⟩, True.intro⟩, step108228⟩, True.intro⟩
  decide +kernel

theorem step56290 : Forces 13 101 10 [1,5,0,2,0,0,7,8,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step108229 : Forces 13 101 11 [1,5,0,2,0,0,7,8,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108230 : Forces 13 101 11 [1,5,10,2,0,0,7,8,0,4,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108231 : Forces 13 101 11 [1,5,0,2,10,0,7,8,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174686 : Forces 13 101 12 [1,5,0,2,0,10,7,8,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174687 : Forces 13 101 12 [1,5,11,2,0,10,7,8,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174688 : Forces 13 101 12 [1,5,0,2,11,10,7,8,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174689 : Forces 13 101 12 [1,5,0,2,0,10,7,8,11,4,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step108232 : Forces 13 101 11 [1,5,0,2,0,10,7,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step174686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174687⟩, True.intro⟩, step174688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108233 : Forces 13 101 11 [1,5,0,2,0,0,7,8,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step56291 : Forces 13 101 10 [1,5,0,2,0,0,7,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step108229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108230⟩, True.intro⟩, step108231⟩, step108232⟩, True.intro⟩, True.intro⟩, step108233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25443 : Forces 13 101 9 [1,5,0,2,0,0,7,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step56286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56287⟩, True.intro⟩, step56288⟩, step56289⟩, True.intro⟩, True.intro⟩, step56290⟩, True.intro⟩, step56291⟩, True.intro⟩
  decide +kernel

theorem step25444 : Forces 13 101 9 [1,5,0,2,0,0,7,0,8,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x64c5a862d25ca41c89e39482c518828c2),(811,p 0x64c5a862d25ca41c89e39482c418820c2),(270,p 0x64c5a862d254941c79e39482c418820c2)] ?_
  decide +kernel

theorem step56292 : Forces 13 101 10 [1,5,0,2,0,0,7,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56293 : Forces 13 101 10 [1,5,9,2,0,0,7,0,0,4,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56294 : Forces 13 101 10 [1,5,0,2,9,0,7,0,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108234 : Forces 13 101 11 [1,5,0,2,0,9,7,0,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108235 : Forces 13 101 11 [1,5,10,2,0,9,7,0,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108236 : Forces 13 101 11 [1,5,0,2,10,9,7,0,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353236 : Forces 13 101 14 [1,5,0,2,0,9,7,10,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353237 : Forces 13 101 14 [1,5,13,2,0,9,7,10,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353238 : Forces 13 101 14 [1,5,0,2,13,9,7,10,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353239 : Forces 13 101 14 [1,5,0,2,0,9,7,10,13,4,8,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step262758 : Forces 13 101 13 [1,5,0,2,0,9,7,10,0,4,8,3] [] Required := by
  refine splitGap ?_ step353236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353237⟩, True.intro⟩, step353238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174690 : Forces 13 101 12 [1,5,0,2,0,9,7,10,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262758
  decide +kernel

theorem step108237 : Forces 13 101 11 [1,5,0,2,0,9,7,10,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174690
  decide +kernel

theorem step108238 : Forces 13 101 11 [1,5,0,2,0,9,7,0,10,4,8,3] [] Required := by
  refine priced 10003 [(196,p 0x32620e25061e39482c518828c2),(196,p 0x2e520e25061e39482c418820c2),(981,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step56295 : Forces 13 101 10 [1,5,0,2,0,9,7,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step108234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108235⟩, True.intro⟩, step108236⟩, True.intro⟩, True.intro⟩, step108237⟩, step108238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108239 : Forces 13 101 11 [1,5,0,2,0,0,7,9,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108240 : Forces 13 101 11 [1,5,10,2,0,0,7,9,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108241 : Forces 13 101 11 [1,5,0,2,10,0,7,9,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353240 : Forces 13 101 14 [1,5,0,2,0,10,7,9,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353241 : Forces 13 101 14 [1,5,13,2,0,10,7,9,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353242 : Forces 13 101 14 [1,5,0,2,13,10,7,9,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353243 : Forces 13 101 14 [1,5,0,2,0,10,7,9,13,4,8,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step262759 : Forces 13 101 13 [1,5,0,2,0,10,7,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step353240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353241⟩, True.intro⟩, step353242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174691 : Forces 13 101 12 [1,5,0,2,0,10,7,9,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262759
  decide +kernel

theorem step108242 : Forces 13 101 11 [1,5,0,2,0,10,7,9,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174691
  decide +kernel

theorem step108243 : Forces 13 101 11 [1,5,0,2,0,0,7,9,10,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step56296 : Forces 13 101 10 [1,5,0,2,0,0,7,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step108239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108240⟩, True.intro⟩, step108241⟩, step108242⟩, True.intro⟩, True.intro⟩, step108243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56297 : Forces 13 101 10 [1,5,0,2,0,0,7,0,9,4,8,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25445 : Forces 13 101 9 [1,5,0,2,0,0,7,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step56292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56293⟩, True.intro⟩, step56294⟩, step56295⟩, True.intro⟩, step56296⟩, step56297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11537 : Forces 13 101 8 [1,5,0,2,0,0,7,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step25439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25440⟩, True.intro⟩, step25441⟩, step25442⟩, True.intro⟩, step25443⟩, step25444⟩, True.intro⟩, step25445⟩, True.intro⟩
  decide +kernel

theorem step25446 : Forces 13 101 9 [1,5,0,2,0,0,0,7,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25447 : Forces 13 101 9 [1,5,8,2,0,0,0,7,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step25448 : Forces 13 101 9 [1,5,0,2,8,0,0,7,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step56298 : Forces 13 101 10 [1,5,0,2,0,8,0,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56299 : Forces 13 101 10 [1,5,9,2,0,8,0,7,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step56300 : Forces 13 101 10 [1,5,0,2,9,8,0,7,0,4,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step56301 : Forces 13 101 10 [1,5,0,2,0,8,9,7,0,4,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step56302 : Forces 13 101 10 [1,5,0,2,0,8,0,7,9,4,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step108244 : Forces 13 101 11 [1,5,0,2,0,8,0,7,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108245 : Forces 13 101 11 [1,5,10,2,0,8,0,7,0,4,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108246 : Forces 13 101 11 [1,5,0,2,10,8,0,7,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174692 : Forces 13 101 12 [1,5,0,2,0,8,10,7,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174693 : Forces 13 101 12 [1,5,11,2,0,8,10,7,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174694 : Forces 13 101 12 [1,5,0,2,11,8,10,7,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174695 : Forces 13 101 12 [1,5,0,2,0,8,10,7,11,4,9,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108247 : Forces 13 101 11 [1,5,0,2,0,8,10,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step174692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174693⟩, True.intro⟩, step174694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108248 : Forces 13 101 11 [1,5,0,2,0,8,0,7,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56303 : Forces 13 101 10 [1,5,0,2,0,8,0,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step108244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108245⟩, True.intro⟩, step108246⟩, True.intro⟩, step108247⟩, True.intro⟩, step108248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25449 : Forces 13 101 9 [1,5,0,2,0,8,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step56298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56299⟩, True.intro⟩, step56300⟩, True.intro⟩, step56301⟩, True.intro⟩, step56302⟩, True.intro⟩, step56303⟩, True.intro⟩
  decide +kernel

theorem step56304 : Forces 13 101 10 [1,5,0,2,0,0,8,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56305 : Forces 13 101 10 [1,5,9,2,0,0,8,7,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step56306 : Forces 13 101 10 [1,5,0,2,9,0,8,7,0,4,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step108249 : Forces 13 101 11 [1,5,0,2,0,9,8,7,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step108250 : Forces 13 101 11 [1,5,10,2,0,9,8,7,0,4,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step108251 : Forces 13 101 11 [1,5,0,2,10,9,8,7,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step108252 : Forces 13 101 11 [1,5,0,2,0,9,8,7,10,4,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step108253 : Forces 13 101 11 [1,5,0,2,0,9,8,7,0,4,10,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step56307 : Forces 13 101 10 [1,5,0,2,0,9,8,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step108249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108250⟩, True.intro⟩, step108251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108252⟩, True.intro⟩, step108253⟩, True.intro⟩
  decide +kernel

theorem step56308 : Forces 13 101 10 [1,5,0,2,0,0,8,7,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step108254 : Forces 13 101 11 [1,5,0,2,0,0,8,7,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108255 : Forces 13 101 11 [1,5,10,2,0,0,8,7,0,4,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108256 : Forces 13 101 11 [1,5,0,2,10,0,8,7,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174696 : Forces 13 101 12 [1,5,0,2,0,10,8,7,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174697 : Forces 13 101 12 [1,5,11,2,0,10,8,7,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174698 : Forces 13 101 12 [1,5,0,2,11,10,8,7,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174699 : Forces 13 101 12 [1,5,0,2,0,10,8,7,11,4,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step108257 : Forces 13 101 11 [1,5,0,2,0,10,8,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step174696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174697⟩, True.intro⟩, step174698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108258 : Forces 13 101 11 [1,5,0,2,0,0,8,7,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step56309 : Forces 13 101 10 [1,5,0,2,0,0,8,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step108254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108255⟩, True.intro⟩, step108256⟩, step108257⟩, True.intro⟩, True.intro⟩, step108258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25450 : Forces 13 101 9 [1,5,0,2,0,0,8,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step56304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56305⟩, True.intro⟩, step56306⟩, step56307⟩, True.intro⟩, True.intro⟩, step56308⟩, True.intro⟩, step56309⟩, True.intro⟩
  decide +kernel

theorem step25451 : Forces 13 101 9 [1,5,0,2,0,0,0,7,8,4,0,3] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step56310 : Forces 13 101 10 [1,5,0,2,0,0,0,7,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56311 : Forces 13 101 10 [1,5,9,2,0,0,0,7,0,4,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56312 : Forces 13 101 10 [1,5,0,2,9,0,0,7,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108259 : Forces 13 101 11 [1,5,0,2,0,9,0,7,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108260 : Forces 13 101 11 [1,5,10,2,0,9,0,7,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108261 : Forces 13 101 11 [1,5,0,2,10,9,0,7,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353244 : Forces 13 101 14 [1,5,0,2,0,9,10,7,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353245 : Forces 13 101 14 [1,5,13,2,0,9,10,7,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353246 : Forces 13 101 14 [1,5,0,2,13,9,10,7,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353247 : Forces 13 101 14 [1,5,0,2,0,9,10,7,13,4,8,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step262760 : Forces 13 101 13 [1,5,0,2,0,9,10,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step353244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353245⟩, True.intro⟩, step353246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174700 : Forces 13 101 12 [1,5,0,2,0,9,10,7,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262760
  decide +kernel

theorem step108262 : Forces 13 101 11 [1,5,0,2,0,9,10,7,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174700
  decide +kernel

theorem step108263 : Forces 13 101 11 [1,5,0,2,0,9,0,7,10,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56313 : Forces 13 101 10 [1,5,0,2,0,9,0,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step108259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108260⟩, True.intro⟩, step108261⟩, True.intro⟩, step108262⟩, True.intro⟩, step108263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108264 : Forces 13 101 11 [1,5,0,2,0,0,9,7,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108265 : Forces 13 101 11 [1,5,10,2,0,0,9,7,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108266 : Forces 13 101 11 [1,5,0,2,10,0,9,7,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353248 : Forces 13 101 14 [1,5,0,2,0,10,9,7,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353249 : Forces 13 101 14 [1,5,13,2,0,10,9,7,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353250 : Forces 13 101 14 [1,5,0,2,13,10,9,7,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353251 : Forces 13 101 14 [1,5,0,2,0,10,9,7,13,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step262761 : Forces 13 101 13 [1,5,0,2,0,10,9,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step353248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353249⟩, True.intro⟩, step353250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174701 : Forces 13 101 12 [1,5,0,2,0,10,9,7,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262761
  decide +kernel

theorem step108267 : Forces 13 101 11 [1,5,0,2,0,10,9,7,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174701
  decide +kernel

theorem step108268 : Forces 13 101 11 [1,5,0,2,0,0,9,7,10,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step56314 : Forces 13 101 10 [1,5,0,2,0,0,9,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step108264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108265⟩, True.intro⟩, step108266⟩, step108267⟩, True.intro⟩, True.intro⟩, step108268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56315 : Forces 13 101 10 [1,5,0,2,0,0,0,7,9,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25452 : Forces 13 101 9 [1,5,0,2,0,0,0,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step56310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56311⟩, True.intro⟩, step56312⟩, step56313⟩, step56314⟩, True.intro⟩, step56315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11538 : Forces 13 101 8 [1,5,0,2,0,0,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step25446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25447⟩, True.intro⟩, step25448⟩, step25449⟩, step25450⟩, True.intro⟩, step25451⟩, True.intro⟩, step25452⟩, True.intro⟩
  decide +kernel

theorem step11539 : Forces 13 101 8 [1,5,0,2,0,0,0,0,7,4,0,3] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
