import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11426 : Forces 13 101 8 [1,4,0,2,0,0,0,0,0,6,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step11427 : Forces 13 101 8 [1,4,7,2,0,0,0,0,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step11428 : Forces 13 101 8 [1,4,0,2,7,0,0,0,0,6,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b5196554c8314418834618830c2),(513,p 0xc98b5195d544831439882c518828c2),(257,p 0xc98b51955344731439882c518828c2),(769,p 0x192d6a2689e318c)] ?_
  decide +kernel

theorem step25284 : Forces 13 101 9 [1,4,0,2,0,7,0,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25285 : Forces 13 101 9 [1,4,8,2,0,7,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step25286 : Forces 13 101 9 [1,4,0,2,8,7,0,0,0,6,0,3] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8cb2a92730839441c834618830c2),(176,p 0x64c5a8cb2a92730839439c834618830c2),(175,p 0x64c5a8caa990730839439c82c518828c2),(527,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step56010 : Forces 13 101 10 [1,4,0,2,0,7,8,0,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step56011 : Forces 13 101 10 [1,4,9,2,0,7,8,0,0,6,0,3] [] Required := by
  refine collision 1 4 5 7 15 ?_
  decide +kernel

theorem step56012 : Forces 13 101 10 [1,4,0,2,9,7,8,0,0,6,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step107831 : Forces 13 101 11 [1,4,0,2,0,7,8,9,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107832 : Forces 13 101 11 [1,4,10,2,0,7,8,9,0,6,0,3] [] Required := by
  refine collision 0 4 6 8 17 ?_
  decide +kernel

theorem step107833 : Forces 13 101 11 [1,4,0,2,10,7,8,9,0,6,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step107834 : Forces 13 101 11 [1,4,0,2,0,7,8,9,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step174099 : Forces 13 101 12 [1,4,0,2,0,7,8,9,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174100 : Forces 13 101 12 [1,4,11,2,0,7,8,9,0,6,10,3] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step174101 : Forces 13 101 12 [1,4,0,2,11,7,8,9,0,6,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step174102 : Forces 13 101 12 [1,4,0,2,0,7,8,9,11,6,10,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step107835 : Forces 13 101 11 [1,4,0,2,0,7,8,9,0,6,10,3] [] Required := by
  refine splitGap ?_ step174099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174100⟩, True.intro⟩, step174101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56013 : Forces 13 101 10 [1,4,0,2,0,7,8,9,0,6,0,3] [] Required := by
  refine splitGap ?_ step107831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107832⟩, True.intro⟩, step107833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107834⟩, True.intro⟩, step107835⟩, True.intro⟩
  decide +kernel

theorem step56014 : Forces 13 101 10 [1,4,0,2,0,7,8,0,9,6,0,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step56015 : Forces 13 101 10 [1,4,0,2,0,7,8,0,0,6,9,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step25287 : Forces 13 101 9 [1,4,0,2,0,7,8,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step56010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56011⟩, True.intro⟩, step56012⟩, True.intro⟩, True.intro⟩, step56013⟩, step56014⟩, True.intro⟩, step56015⟩, True.intro⟩
  decide +kernel

theorem step56016 : Forces 13 101 10 [1,4,0,2,0,7,0,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56017 : Forces 13 101 10 [1,4,9,2,0,7,0,8,0,6,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step56018 : Forces 13 101 10 [1,4,0,2,9,7,0,8,0,6,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step107836 : Forces 13 101 11 [1,4,0,2,0,7,9,8,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107837 : Forces 13 101 11 [1,4,10,2,0,7,9,8,0,6,0,3] [] Required := by
  refine collision 0 4 6 8 17 ?_
  decide +kernel

theorem step107838 : Forces 13 101 11 [1,4,0,2,10,7,9,8,0,6,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step107839 : Forces 13 101 11 [1,4,0,2,0,7,9,8,10,6,0,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step107840 : Forces 13 101 11 [1,4,0,2,0,7,9,8,0,6,10,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step56019 : Forces 13 101 10 [1,4,0,2,0,7,9,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step107836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107837⟩, True.intro⟩, step107838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107839⟩, True.intro⟩, step107840⟩, True.intro⟩
  decide +kernel

theorem step56020 : Forces 13 101 10 [1,4,0,2,0,7,0,8,9,6,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step107841 : Forces 13 101 11 [1,4,0,2,0,7,0,8,0,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107842 : Forces 13 101 11 [1,4,10,2,0,7,0,8,0,6,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107843 : Forces 13 101 11 [1,4,0,2,10,7,0,8,0,6,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107844 : Forces 13 101 11 [1,4,0,2,0,7,10,8,0,6,9,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step107845 : Forces 13 101 11 [1,4,0,2,0,7,0,8,10,6,9,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step56021 : Forces 13 101 10 [1,4,0,2,0,7,0,8,0,6,9,3] [] Required := by
  refine splitGap ?_ step107841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107842⟩, True.intro⟩, step107843⟩, True.intro⟩, step107844⟩, True.intro⟩, step107845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25288 : Forces 13 101 9 [1,4,0,2,0,7,0,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step56016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56017⟩, True.intro⟩, step56018⟩, True.intro⟩, step56019⟩, True.intro⟩, step56020⟩, True.intro⟩, step56021⟩, True.intro⟩
  decide +kernel

theorem step25289 : Forces 13 101 9 [1,4,0,2,0,7,0,0,8,6,0,3] [] Required := by
  refine priced 10002 [(84,p 0x64c5a862d265728e622414834518828c2),(336,p 0x64c5a862d265524e61e394834518828c2),(84,p 0x64c5a862d265524e61e39482c418820c2),(84,p 0x64c5a862d25d320e61e39482c418820c2),(588,p 0x64c5a862d255320e61e39482c418820c2),(85,p 0x64c5a862d255320e61a314824418820c2)] ?_
  decide +kernel

theorem step56022 : Forces 13 101 10 [1,4,0,2,0,7,0,0,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56023 : Forces 13 101 10 [1,4,9,2,0,7,0,0,0,6,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56024 : Forces 13 101 10 [1,4,0,2,9,7,0,0,0,6,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107846 : Forces 13 101 11 [1,4,0,2,0,7,9,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107847 : Forces 13 101 11 [1,4,10,2,0,7,9,0,0,6,8,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107848 : Forces 13 101 11 [1,4,0,2,10,7,9,0,0,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step262320 : Forces 13 101 13 [1,4,0,2,0,7,9,10,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262321 : Forces 13 101 13 [1,4,12,2,0,7,9,10,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262322 : Forces 13 101 13 [1,4,0,2,12,7,9,10,0,6,8,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262323 : Forces 13 101 13 [1,4,0,2,0,7,9,10,12,6,8,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step174103 : Forces 13 101 12 [1,4,0,2,0,7,9,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step262320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262321⟩, True.intro⟩, step262322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107849 : Forces 13 101 11 [1,4,0,2,0,7,9,10,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step174103
  decide +kernel

theorem step107850 : Forces 13 101 11 [1,4,0,2,0,7,9,0,10,6,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56025 : Forces 13 101 10 [1,4,0,2,0,7,9,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step107846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107847⟩, True.intro⟩, step107848⟩, True.intro⟩, True.intro⟩, step107849⟩, step107850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107851 : Forces 13 101 11 [1,4,0,2,0,7,0,9,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107852 : Forces 13 101 11 [1,4,10,2,0,7,0,9,0,6,8,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107853 : Forces 13 101 11 [1,4,0,2,10,7,0,9,0,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step107854 : Forces 13 101 11 [1,4,0,2,0,7,10,9,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107855 : Forces 13 101 11 [1,4,0,2,0,7,0,9,10,6,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56026 : Forces 13 101 10 [1,4,0,2,0,7,0,9,0,6,8,3] [] Required := by
  refine splitGap ?_ step107851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107852⟩, True.intro⟩, step107853⟩, True.intro⟩, step107854⟩, True.intro⟩, step107855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56027 : Forces 13 101 10 [1,4,0,2,0,7,0,0,9,6,8,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25290 : Forces 13 101 9 [1,4,0,2,0,7,0,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step56022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56023⟩, True.intro⟩, step56024⟩, True.intro⟩, step56025⟩, step56026⟩, step56027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11429 : Forces 13 101 8 [1,4,0,2,0,7,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step25284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25285⟩, True.intro⟩, step25286⟩, True.intro⟩, step25287⟩, step25288⟩, step25289⟩, True.intro⟩, step25290⟩, True.intro⟩
  decide +kernel

theorem step25291 : Forces 13 101 9 [1,4,0,2,0,0,7,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25292 : Forces 13 101 9 [1,4,8,2,0,0,7,0,0,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step25293 : Forces 13 101 9 [1,4,0,2,8,0,7,0,0,6,0,3] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step56028 : Forces 13 101 10 [1,4,0,2,0,8,7,0,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step56029 : Forces 13 101 10 [1,4,9,2,0,8,7,0,0,6,0,3] [] Required := by
  refine collision 1 4 5 7 15 ?_
  decide +kernel

theorem step56030 : Forces 13 101 10 [1,4,0,2,9,8,7,0,0,6,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step107856 : Forces 13 101 11 [1,4,0,2,0,8,7,9,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107857 : Forces 13 101 11 [1,4,10,2,0,8,7,9,0,6,0,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step107858 : Forces 13 101 11 [1,4,0,2,10,8,7,9,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107859 : Forces 13 101 11 [1,4,0,2,0,8,7,9,10,6,0,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step107860 : Forces 13 101 11 [1,4,0,2,0,8,7,9,0,6,10,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step56031 : Forces 13 101 10 [1,4,0,2,0,8,7,9,0,6,0,3] [] Required := by
  refine splitGap ?_ step107856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107857⟩, True.intro⟩, step107858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107859⟩, True.intro⟩, step107860⟩, True.intro⟩
  decide +kernel

theorem step56032 : Forces 13 101 10 [1,4,0,2,0,8,7,0,9,6,0,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step56033 : Forces 13 101 10 [1,4,0,2,0,8,7,0,0,6,9,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step25294 : Forces 13 101 9 [1,4,0,2,0,8,7,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step56028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56029⟩, True.intro⟩, step56030⟩, True.intro⟩, True.intro⟩, step56031⟩, step56032⟩, True.intro⟩, step56033⟩, True.intro⟩
  decide +kernel

theorem step56034 : Forces 13 101 10 [1,4,0,2,0,0,7,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56035 : Forces 13 101 10 [1,4,9,2,0,0,7,8,0,6,0,3] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step56036 : Forces 13 101 10 [1,4,0,2,9,0,7,8,0,6,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step107861 : Forces 13 101 11 [1,4,0,2,0,9,7,8,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107862 : Forces 13 101 11 [1,4,10,2,0,9,7,8,0,6,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107863 : Forces 13 101 11 [1,4,0,2,10,9,7,8,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107864 : Forces 13 101 11 [1,4,0,2,0,9,7,8,10,6,0,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step107865 : Forces 13 101 11 [1,4,0,2,0,9,7,8,0,6,10,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step56037 : Forces 13 101 10 [1,4,0,2,0,9,7,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step107861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107862⟩, True.intro⟩, step107863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107864⟩, True.intro⟩, step107865⟩, True.intro⟩
  decide +kernel

theorem step56038 : Forces 13 101 10 [1,4,0,2,0,0,7,8,9,6,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step56039 : Forces 13 101 10 [1,4,0,2,0,0,7,8,0,6,9,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step25295 : Forces 13 101 9 [1,4,0,2,0,0,7,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step56034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56035⟩, True.intro⟩, step56036⟩, step56037⟩, True.intro⟩, True.intro⟩, step56038⟩, True.intro⟩, step56039⟩, True.intro⟩
  decide +kernel

theorem step25296 : Forces 13 101 9 [1,4,0,2,0,0,7,0,8,6,0,3] [] Required := by
  refine priced 9998 [(270,p 0x64c5a862d25ca41c89e39482c518828c2),(811,p 0x64c5a862d25ca41c89e39482c418820c2),(270,p 0x64c5a862d254941c79e39482c418820c2)] ?_
  decide +kernel

theorem step56040 : Forces 13 101 10 [1,4,0,2,0,0,7,0,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56041 : Forces 13 101 10 [1,4,9,2,0,0,7,0,0,6,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56042 : Forces 13 101 10 [1,4,0,2,9,0,7,0,0,6,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107866 : Forces 13 101 11 [1,4,0,2,0,9,7,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107867 : Forces 13 101 11 [1,4,10,2,0,9,7,0,0,6,8,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107868 : Forces 13 101 11 [1,4,0,2,10,9,7,0,0,6,8,3] [] Required := by
  refine priced 10003 [(1429,p 0x1954941c420c2c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step107869 : Forces 13 101 11 [1,4,0,2,0,9,7,10,0,6,8,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step107870 : Forces 13 101 11 [1,4,0,2,0,9,7,0,10,6,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56043 : Forces 13 101 10 [1,4,0,2,0,9,7,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step107866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107867⟩, True.intro⟩, step107868⟩, True.intro⟩, True.intro⟩, step107869⟩, step107870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107871 : Forces 13 101 11 [1,4,0,2,0,0,7,9,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107872 : Forces 13 101 11 [1,4,10,2,0,0,7,9,0,6,8,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107873 : Forces 13 101 11 [1,4,0,2,10,0,7,9,0,6,8,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(370,p 0x318c)] ?_
  decide +kernel

theorem step107874 : Forces 13 101 11 [1,4,0,2,0,10,7,9,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107875 : Forces 13 101 11 [1,4,0,2,0,0,7,9,10,6,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56044 : Forces 13 101 10 [1,4,0,2,0,0,7,9,0,6,8,3] [] Required := by
  refine splitGap ?_ step107871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107872⟩, True.intro⟩, step107873⟩, step107874⟩, True.intro⟩, True.intro⟩, step107875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56045 : Forces 13 101 10 [1,4,0,2,0,0,7,0,9,6,8,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25297 : Forces 13 101 9 [1,4,0,2,0,0,7,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step56040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56041⟩, True.intro⟩, step56042⟩, step56043⟩, True.intro⟩, step56044⟩, step56045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11430 : Forces 13 101 8 [1,4,0,2,0,0,7,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step25291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25292⟩, True.intro⟩, step25293⟩, step25294⟩, True.intro⟩, step25295⟩, step25296⟩, True.intro⟩, step25297⟩, True.intro⟩
  decide +kernel

theorem step25298 : Forces 13 101 9 [1,4,0,2,0,0,0,7,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25299 : Forces 13 101 9 [1,4,8,2,0,0,0,7,0,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step25300 : Forces 13 101 9 [1,4,0,2,8,0,0,7,0,6,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step56046 : Forces 13 101 10 [1,4,0,2,0,8,0,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56047 : Forces 13 101 10 [1,4,9,2,0,8,0,7,0,6,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step56048 : Forces 13 101 10 [1,4,0,2,9,8,0,7,0,6,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step107876 : Forces 13 101 11 [1,4,0,2,0,8,9,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107877 : Forces 13 101 11 [1,4,10,2,0,8,9,7,0,6,0,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step107878 : Forces 13 101 11 [1,4,0,2,10,8,9,7,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107879 : Forces 13 101 11 [1,4,0,2,0,8,9,7,10,6,0,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step107880 : Forces 13 101 11 [1,4,0,2,0,8,9,7,0,6,10,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step56049 : Forces 13 101 10 [1,4,0,2,0,8,9,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step107876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107877⟩, True.intro⟩, step107878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107879⟩, True.intro⟩, step107880⟩, True.intro⟩
  decide +kernel

theorem step56050 : Forces 13 101 10 [1,4,0,2,0,8,0,7,9,6,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step107881 : Forces 13 101 11 [1,4,0,2,0,8,0,7,0,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107882 : Forces 13 101 11 [1,4,10,2,0,8,0,7,0,6,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107883 : Forces 13 101 11 [1,4,0,2,10,8,0,7,0,6,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107884 : Forces 13 101 11 [1,4,0,2,0,8,10,7,0,6,9,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107885 : Forces 13 101 11 [1,4,0,2,0,8,0,7,10,6,9,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56051 : Forces 13 101 10 [1,4,0,2,0,8,0,7,0,6,9,3] [] Required := by
  refine splitGap ?_ step107881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107882⟩, True.intro⟩, step107883⟩, True.intro⟩, step107884⟩, True.intro⟩, step107885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25301 : Forces 13 101 9 [1,4,0,2,0,8,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step56046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56047⟩, True.intro⟩, step56048⟩, True.intro⟩, step56049⟩, True.intro⟩, step56050⟩, True.intro⟩, step56051⟩, True.intro⟩
  decide +kernel

theorem step56052 : Forces 13 101 10 [1,4,0,2,0,0,8,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56053 : Forces 13 101 10 [1,4,9,2,0,0,8,7,0,6,0,3] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step56054 : Forces 13 101 10 [1,4,0,2,9,0,8,7,0,6,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step107886 : Forces 13 101 11 [1,4,0,2,0,9,8,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107887 : Forces 13 101 11 [1,4,10,2,0,9,8,7,0,6,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107888 : Forces 13 101 11 [1,4,0,2,10,9,8,7,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107889 : Forces 13 101 11 [1,4,0,2,0,9,8,7,10,6,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step174104 : Forces 13 101 12 [1,4,0,2,0,9,8,7,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174105 : Forces 13 101 12 [1,4,11,2,0,9,8,7,0,6,10,3] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step174106 : Forces 13 101 12 [1,4,0,2,11,9,8,7,0,6,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step174107 : Forces 13 101 12 [1,4,0,2,0,9,8,7,11,6,10,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step107890 : Forces 13 101 11 [1,4,0,2,0,9,8,7,0,6,10,3] [] Required := by
  refine splitGap ?_ step174104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174105⟩, True.intro⟩, step174106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56055 : Forces 13 101 10 [1,4,0,2,0,9,8,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step107886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107887⟩, True.intro⟩, step107888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107889⟩, True.intro⟩, step107890⟩, True.intro⟩
  decide +kernel

theorem step56056 : Forces 13 101 10 [1,4,0,2,0,0,8,7,9,6,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step56057 : Forces 13 101 10 [1,4,0,2,0,0,8,7,0,6,9,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step25302 : Forces 13 101 9 [1,4,0,2,0,0,8,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step56052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56053⟩, True.intro⟩, step56054⟩, step56055⟩, True.intro⟩, True.intro⟩, step56056⟩, True.intro⟩, step56057⟩, True.intro⟩
  decide +kernel

theorem step25303 : Forces 13 101 9 [1,4,0,2,0,0,0,7,8,6,0,3] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step56058 : Forces 13 101 10 [1,4,0,2,0,0,0,7,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56059 : Forces 13 101 10 [1,4,9,2,0,0,0,7,0,6,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56060 : Forces 13 101 10 [1,4,0,2,9,0,0,7,0,6,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107891 : Forces 13 101 11 [1,4,0,2,0,9,0,7,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107892 : Forces 13 101 11 [1,4,10,2,0,9,0,7,0,6,8,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107893 : Forces 13 101 11 [1,4,0,2,10,9,0,7,0,6,8,3] [] Required := by
  refine priced 9996 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(312,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step107894 : Forces 13 101 11 [1,4,0,2,0,9,10,7,0,6,8,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step107895 : Forces 13 101 11 [1,4,0,2,0,9,0,7,10,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56061 : Forces 13 101 10 [1,4,0,2,0,9,0,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step107891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107892⟩, True.intro⟩, step107893⟩, True.intro⟩, step107894⟩, True.intro⟩, step107895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107896 : Forces 13 101 11 [1,4,0,2,0,0,9,7,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107897 : Forces 13 101 11 [1,4,10,2,0,0,9,7,0,6,8,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107898 : Forces 13 101 11 [1,4,0,2,10,0,9,7,0,6,8,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(370,p 0x318c)] ?_
  decide +kernel

theorem step262324 : Forces 13 101 13 [1,4,0,2,0,10,9,7,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262325 : Forces 13 101 13 [1,4,12,2,0,10,9,7,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262326 : Forces 13 101 13 [1,4,0,2,12,10,9,7,0,6,8,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262327 : Forces 13 101 13 [1,4,0,2,0,10,9,7,12,6,8,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step174108 : Forces 13 101 12 [1,4,0,2,0,10,9,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step262324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262325⟩, True.intro⟩, step262326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107899 : Forces 13 101 11 [1,4,0,2,0,10,9,7,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step174108
  decide +kernel

theorem step107900 : Forces 13 101 11 [1,4,0,2,0,0,9,7,10,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56062 : Forces 13 101 10 [1,4,0,2,0,0,9,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step107896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107897⟩, True.intro⟩, step107898⟩, step107899⟩, True.intro⟩, True.intro⟩, step107900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56063 : Forces 13 101 10 [1,4,0,2,0,0,0,7,9,6,8,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step25304 : Forces 13 101 9 [1,4,0,2,0,0,0,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step56058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56059⟩, True.intro⟩, step56060⟩, step56061⟩, step56062⟩, True.intro⟩, step56063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11431 : Forces 13 101 8 [1,4,0,2,0,0,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step25298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25299⟩, True.intro⟩, step25300⟩, step25301⟩, step25302⟩, True.intro⟩, step25303⟩, True.intro⟩, step25304⟩, True.intro⟩
  decide +kernel

theorem step11432 : Forces 13 101 8 [1,4,0,2,0,0,0,0,7,6,0,3] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25305 : Forces 13 101 9 [1,4,0,2,0,0,0,0,0,6,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step25306 : Forces 13 101 9 [1,4,8,2,0,0,0,0,0,6,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25307 : Forces 13 101 9 [1,4,0,2,8,0,0,0,0,6,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step56064 : Forces 13 101 10 [1,4,0,2,0,8,0,0,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56065 : Forces 13 101 10 [1,4,9,2,0,8,0,0,0,6,7,3] [] Required := by
  refine collision 0 4 9 12 16 ?_
  decide +kernel

theorem step56066 : Forces 13 101 10 [1,4,0,2,9,8,0,0,0,6,7,3] [] Required := by
  refine priced 40 [(2,p 0xcb2a92730839441c834618830c2),(1,p 0xcae990730739439c82c518828c2),(1,p 0xca6890730739439c82c418820c2),(5,p 0x9a239ce)] ?_
  decide +kernel

theorem step174109 : Forces 13 101 12 [1,4,0,2,0,8,9,0,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174110 : Forces 13 101 12 [1,4,11,2,0,8,9,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174111 : Forces 13 101 12 [1,4,0,2,11,8,9,0,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262328 : Forces 13 101 13 [1,4,0,2,0,8,9,11,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262329 : Forces 13 101 13 [1,4,12,2,0,8,9,11,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step262330 : Forces 13 101 13 [1,4,0,2,12,8,9,11,0,6,7,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step262331 : Forces 13 101 13 [1,4,0,2,0,8,9,11,12,6,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step174112 : Forces 13 101 12 [1,4,0,2,0,8,9,11,0,6,7,3] [] Required := by
  refine splitGap ?_ step262328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262329⟩, True.intro⟩, step262330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174113 : Forces 13 101 12 [1,4,0,2,0,8,9,0,11,6,7,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step107901 : Forces 13 101 11 [1,4,0,2,0,8,9,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step174109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174110⟩, True.intro⟩, step174111⟩, True.intro⟩, True.intro⟩, step174112⟩, step174113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56067 : Forces 13 101 10 [1,4,0,2,0,8,9,0,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step107901
  decide +kernel

theorem step174114 : Forces 13 101 12 [1,4,0,2,0,8,0,9,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174115 : Forces 13 101 12 [1,4,11,2,0,8,0,9,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174116 : Forces 13 101 12 [1,4,0,2,11,8,0,9,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262332 : Forces 13 101 13 [1,4,0,2,0,8,11,9,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262333 : Forces 13 101 13 [1,4,12,2,0,8,11,9,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step262334 : Forces 13 101 13 [1,4,0,2,12,8,11,9,0,6,7,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step262335 : Forces 13 101 13 [1,4,0,2,0,8,11,9,12,6,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step174117 : Forces 13 101 12 [1,4,0,2,0,8,11,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step262332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262333⟩, True.intro⟩, step262334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174118 : Forces 13 101 12 [1,4,0,2,0,8,0,9,11,6,7,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107902 : Forces 13 101 11 [1,4,0,2,0,8,0,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step174114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174115⟩, True.intro⟩, step174116⟩, True.intro⟩, step174117⟩, True.intro⟩, step174118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56068 : Forces 13 101 10 [1,4,0,2,0,8,0,9,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step107902
  decide +kernel

theorem step56069 : Forces 13 101 10 [1,4,0,2,0,8,0,0,9,6,7,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25308 : Forces 13 101 9 [1,4,0,2,0,8,0,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step56064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56065⟩, True.intro⟩, step56066⟩, True.intro⟩, step56067⟩, step56068⟩, step56069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56070 : Forces 13 101 10 [1,4,0,2,0,0,8,0,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56071 : Forces 13 101 10 [1,4,9,2,0,0,8,0,0,6,7,3] [] Required := by
  refine collision 0 4 9 12 16 ?_
  decide +kernel

theorem step56072 : Forces 13 101 10 [1,4,0,2,9,0,8,0,0,6,7,3] [] Required := by
  refine priced 10001 [(556,p 0xcae520e44831439882c518828c2),(555,p 0xcaa4a0e44731439882c518828c2),(1111,p 0x4c8420318c),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step174119 : Forces 13 101 12 [1,4,0,2,0,9,8,0,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174120 : Forces 13 101 12 [1,4,11,2,0,9,8,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174121 : Forces 13 101 12 [1,4,0,2,11,9,8,0,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262336 : Forces 13 101 13 [1,4,0,2,0,9,8,11,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262337 : Forces 13 101 13 [1,4,12,2,0,9,8,11,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step432988 : Forces 13 101 16 [1,4,0,2,12,9,8,11,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432989 : Forces 13 101 16 [1,4,15,2,12,9,8,11,0,6,7,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step432990 : Forces 13 101 16 [1,4,0,2,12,9,8,11,15,6,7,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step405927 : Forces 13 101 15 [1,4,0,2,12,9,8,11,0,6,7,3] [] Required := by
  refine splitGap ?_ step432988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353101 : Forces 13 101 14 [1,4,0,2,12,9,8,11,0,6,7,3] [] Required := by
  refine advance 3 5 ?_ step405927
  decide +kernel

theorem step262338 : Forces 13 101 13 [1,4,0,2,12,9,8,11,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step353101
  decide +kernel

theorem step262339 : Forces 13 101 13 [1,4,0,2,0,9,8,11,12,6,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step174122 : Forces 13 101 12 [1,4,0,2,0,9,8,11,0,6,7,3] [] Required := by
  refine splitGap ?_ step262336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262337⟩, True.intro⟩, step262338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174123 : Forces 13 101 12 [1,4,0,2,0,9,8,0,11,6,7,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step107903 : Forces 13 101 11 [1,4,0,2,0,9,8,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step174119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174120⟩, True.intro⟩, step174121⟩, True.intro⟩, True.intro⟩, step174122⟩, step174123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56073 : Forces 13 101 10 [1,4,0,2,0,9,8,0,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step107903
  decide +kernel

theorem step174124 : Forces 13 101 12 [1,4,0,2,0,0,8,9,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174125 : Forces 13 101 12 [1,4,11,2,0,0,8,9,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174126 : Forces 13 101 12 [1,4,0,2,11,0,8,9,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262340 : Forces 13 101 13 [1,4,0,2,0,11,8,9,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262341 : Forces 13 101 13 [1,4,12,2,0,11,8,9,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step432991 : Forces 13 101 16 [1,4,0,2,12,11,8,9,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432992 : Forces 13 101 16 [1,4,15,2,12,11,8,9,0,6,7,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step432993 : Forces 13 101 16 [1,4,0,2,12,11,8,9,15,6,7,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step405928 : Forces 13 101 15 [1,4,0,2,12,11,8,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step432991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353102 : Forces 13 101 14 [1,4,0,2,12,11,8,9,0,6,7,3] [] Required := by
  refine advance 3 5 ?_ step405928
  decide +kernel

theorem step262342 : Forces 13 101 13 [1,4,0,2,12,11,8,9,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step353102
  decide +kernel

theorem step262343 : Forces 13 101 13 [1,4,0,2,0,11,8,9,12,6,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step174127 : Forces 13 101 12 [1,4,0,2,0,11,8,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step262340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262341⟩, True.intro⟩, step262342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174128 : Forces 13 101 12 [1,4,0,2,0,0,8,9,11,6,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step107904 : Forces 13 101 11 [1,4,0,2,0,0,8,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step174124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174125⟩, True.intro⟩, step174126⟩, step174127⟩, True.intro⟩, True.intro⟩, step174128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56074 : Forces 13 101 10 [1,4,0,2,0,0,8,9,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step107904
  decide +kernel

theorem step56075 : Forces 13 101 10 [1,4,0,2,0,0,8,0,9,6,7,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25309 : Forces 13 101 9 [1,4,0,2,0,0,8,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step56070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56071⟩, True.intro⟩, step56072⟩, step56073⟩, True.intro⟩, step56074⟩, step56075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56076 : Forces 13 101 10 [1,4,0,2,0,0,0,8,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56077 : Forces 13 101 10 [1,4,9,2,0,0,0,8,0,6,7,3] [] Required := by
  refine collision 0 4 9 12 16 ?_
  decide +kernel

theorem step56078 : Forces 13 101 10 [1,4,0,2,9,0,0,8,0,6,7,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544731439882c518828c2),(1333,p 0x1e318c)] ?_
  decide +kernel

theorem step174129 : Forces 13 101 12 [1,4,0,2,0,9,0,8,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174130 : Forces 13 101 12 [1,4,11,2,0,9,0,8,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174131 : Forces 13 101 12 [1,4,0,2,11,9,0,8,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262344 : Forces 13 101 13 [1,4,0,2,0,9,11,8,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262345 : Forces 13 101 13 [1,4,12,2,0,9,11,8,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step432994 : Forces 13 101 16 [1,4,0,2,12,9,11,8,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432995 : Forces 13 101 16 [1,4,15,2,12,9,11,8,0,6,7,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step432996 : Forces 13 101 16 [1,4,0,2,12,9,11,8,15,6,7,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step405929 : Forces 13 101 15 [1,4,0,2,12,9,11,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step432994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353103 : Forces 13 101 14 [1,4,0,2,12,9,11,8,0,6,7,3] [] Required := by
  refine advance 3 5 ?_ step405929
  decide +kernel

theorem step262346 : Forces 13 101 13 [1,4,0,2,12,9,11,8,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step353103
  decide +kernel

theorem step262347 : Forces 13 101 13 [1,4,0,2,0,9,11,8,12,6,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step174132 : Forces 13 101 12 [1,4,0,2,0,9,11,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step262344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262345⟩, True.intro⟩, step262346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174133 : Forces 13 101 12 [1,4,0,2,0,9,0,8,11,6,7,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107905 : Forces 13 101 11 [1,4,0,2,0,9,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step174129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174130⟩, True.intro⟩, step174131⟩, True.intro⟩, step174132⟩, True.intro⟩, step174133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56079 : Forces 13 101 10 [1,4,0,2,0,9,0,8,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step107905
  decide +kernel

theorem step174134 : Forces 13 101 12 [1,4,0,2,0,0,9,8,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174135 : Forces 13 101 12 [1,4,11,2,0,0,9,8,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174136 : Forces 13 101 12 [1,4,0,2,11,0,9,8,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262348 : Forces 13 101 13 [1,4,0,2,0,11,9,8,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262349 : Forces 13 101 13 [1,4,12,2,0,11,9,8,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step432997 : Forces 13 101 16 [1,4,0,2,12,11,9,8,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432998 : Forces 13 101 16 [1,4,15,2,12,11,9,8,0,6,7,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step432999 : Forces 13 101 16 [1,4,0,2,12,11,9,8,15,6,7,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step405930 : Forces 13 101 15 [1,4,0,2,12,11,9,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step432997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353104 : Forces 13 101 14 [1,4,0,2,12,11,9,8,0,6,7,3] [] Required := by
  refine advance 3 5 ?_ step405930
  decide +kernel

theorem step262350 : Forces 13 101 13 [1,4,0,2,12,11,9,8,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step353104
  decide +kernel

theorem step262351 : Forces 13 101 13 [1,4,0,2,0,11,9,8,12,6,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step174137 : Forces 13 101 12 [1,4,0,2,0,11,9,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step262348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262349⟩, True.intro⟩, step262350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174138 : Forces 13 101 12 [1,4,0,2,0,0,9,8,11,6,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step107906 : Forces 13 101 11 [1,4,0,2,0,0,9,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step174134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174135⟩, True.intro⟩, step174136⟩, step174137⟩, True.intro⟩, True.intro⟩, step174138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56080 : Forces 13 101 10 [1,4,0,2,0,0,9,8,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step107906
  decide +kernel

theorem step56081 : Forces 13 101 10 [1,4,0,2,0,0,0,8,9,6,7,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step25310 : Forces 13 101 9 [1,4,0,2,0,0,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step56076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56077⟩, True.intro⟩, step56078⟩, step56079⟩, step56080⟩, True.intro⟩, step56081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25311 : Forces 13 101 9 [1,4,0,2,0,0,0,0,8,6,7,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step11433 : Forces 13 101 8 [1,4,0,2,0,0,0,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step25305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25306⟩, True.intro⟩, step25307⟩, step25308⟩, step25309⟩, step25310⟩, step25311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4672 : Forces 13 101 7 [1,4,0,2,0,0,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step11426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11427⟩, True.intro⟩, step11428⟩, step11429⟩, step11430⟩, step11431⟩, step11432⟩, True.intro⟩, step11433⟩, True.intro⟩
  decide +kernel

end Pure13L101
