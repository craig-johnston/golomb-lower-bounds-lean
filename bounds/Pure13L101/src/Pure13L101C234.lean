import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25207 : Forces 13 101 9 [1,4,0,2,0,6,0,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25208 : Forces 13 101 9 [1,4,8,2,0,6,0,0,0,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step25209 : Forces 13 101 9 [1,4,0,2,8,6,0,0,0,7,0,3] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8cb2a92730839441c834618830c2),(176,p 0x64c5a8cb2a92730839439c834618830c2),(175,p 0x64c5a8caa990730839439c82c518828c2),(527,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step55794 : Forces 13 101 10 [1,4,0,2,0,6,8,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55795 : Forces 13 101 10 [1,4,9,2,0,6,8,0,0,7,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step55796 : Forces 13 101 10 [1,4,0,2,9,6,8,0,0,7,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step107660 : Forces 13 101 11 [1,4,0,2,0,6,8,9,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107661 : Forces 13 101 11 [1,4,10,2,0,6,8,9,0,7,0,3] [] Required := by
  refine collision 0 4 6 8 17 ?_
  decide +kernel

theorem step107662 : Forces 13 101 11 [1,4,0,2,10,6,8,9,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107663 : Forces 13 101 11 [1,4,0,2,0,6,8,9,10,7,0,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step107664 : Forces 13 101 11 [1,4,0,2,0,6,8,9,0,7,10,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step55797 : Forces 13 101 10 [1,4,0,2,0,6,8,9,0,7,0,3] [] Required := by
  refine splitGap ?_ step107660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107661⟩, True.intro⟩, step107662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107663⟩, True.intro⟩, step107664⟩, True.intro⟩
  decide +kernel

theorem step55798 : Forces 13 101 10 [1,4,0,2,0,6,8,0,9,7,0,3] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step107665 : Forces 13 101 11 [1,4,0,2,0,6,8,0,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107666 : Forces 13 101 11 [1,4,10,2,0,6,8,0,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107667 : Forces 13 101 11 [1,4,0,2,10,6,8,0,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step173921 : Forces 13 101 12 [1,4,0,2,0,6,8,10,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173922 : Forces 13 101 12 [1,4,11,2,0,6,8,10,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step173923 : Forces 13 101 12 [1,4,0,2,11,6,8,10,0,7,9,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step173924 : Forces 13 101 12 [1,4,0,2,0,6,8,10,11,7,9,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107668 : Forces 13 101 11 [1,4,0,2,0,6,8,10,0,7,9,3] [] Required := by
  refine splitGap ?_ step173921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173922⟩, True.intro⟩, step173923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107669 : Forces 13 101 11 [1,4,0,2,0,6,8,0,10,7,9,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55799 : Forces 13 101 10 [1,4,0,2,0,6,8,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step107665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107666⟩, True.intro⟩, step107667⟩, True.intro⟩, True.intro⟩, step107668⟩, step107669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25210 : Forces 13 101 9 [1,4,0,2,0,6,8,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step55794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55795⟩, True.intro⟩, step55796⟩, True.intro⟩, True.intro⟩, step55797⟩, step55798⟩, True.intro⟩, step55799⟩, True.intro⟩
  decide +kernel

theorem step55800 : Forces 13 101 10 [1,4,0,2,0,6,0,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55801 : Forces 13 101 10 [1,4,9,2,0,6,0,8,0,7,0,3] [] Required := by
  refine priced 10003 [(198,p 0x3262d464c4a0c96731120a41051862883142),(39,p 0x3262d464c4a0b92730f1ca40e51852882942),(237,p 0x3262d464b4a0a90730f18a40c51852882942),(40,p 0xc98b5192d282641cc3c62903146),(277,p 0xc98b51925282641cc3c62902946),(39,p 0xc98b51925282641cc3462902946),(296,p 0xc98b51525282241cc3452902946),(317,p 0x64c5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step55802 : Forces 13 101 10 [1,4,0,2,9,6,0,8,0,7,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step107670 : Forces 13 101 11 [1,4,0,2,0,6,9,8,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107671 : Forces 13 101 11 [1,4,10,2,0,6,9,8,0,7,0,3] [] Required := by
  refine collision 0 4 6 8 17 ?_
  decide +kernel

theorem step107672 : Forces 13 101 11 [1,4,0,2,10,6,9,8,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107673 : Forces 13 101 11 [1,4,0,2,0,6,9,8,10,7,0,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step107674 : Forces 13 101 11 [1,4,0,2,0,6,9,8,0,7,10,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step55803 : Forces 13 101 10 [1,4,0,2,0,6,9,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step107670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107671⟩, True.intro⟩, step107672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107673⟩, True.intro⟩, step107674⟩, True.intro⟩
  decide +kernel

theorem step55804 : Forces 13 101 10 [1,4,0,2,0,6,0,8,9,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step107675 : Forces 13 101 11 [1,4,0,2,0,6,0,8,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107676 : Forces 13 101 11 [1,4,10,2,0,6,0,8,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107677 : Forces 13 101 11 [1,4,0,2,10,6,0,8,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107678 : Forces 13 101 11 [1,4,0,2,0,6,10,8,0,7,9,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step107679 : Forces 13 101 11 [1,4,0,2,0,6,0,8,10,7,9,3] [] Required := by
  refine priced 33 [(2,p 0x1524e622414834518828c2),(1,p 0x1324e61a31482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step55805 : Forces 13 101 10 [1,4,0,2,0,6,0,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step107675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107676⟩, True.intro⟩, step107677⟩, True.intro⟩, step107678⟩, True.intro⟩, step107679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25211 : Forces 13 101 9 [1,4,0,2,0,6,0,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step55800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55801⟩, True.intro⟩, step55802⟩, True.intro⟩, step55803⟩, True.intro⟩, step55804⟩, True.intro⟩, step55805⟩, True.intro⟩
  decide +kernel

theorem step25212 : Forces 13 101 9 [1,4,0,2,0,6,0,0,8,7,0,3] [] Required := by
  refine priced 10002 [(84,p 0x64c5a862d265728e622414834518828c2),(336,p 0x64c5a862d265524e61e394834518828c2),(84,p 0x64c5a862d265524e61e39482c418820c2),(84,p 0x64c5a862d25d320e61e39482c418820c2),(588,p 0x64c5a862d255320e61e39482c418820c2),(85,p 0x64c5a862d255320e61a314824418820c2)] ?_
  decide +kernel

theorem step55806 : Forces 13 101 10 [1,4,0,2,0,6,0,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55807 : Forces 13 101 10 [1,4,9,2,0,6,0,0,0,7,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55808 : Forces 13 101 10 [1,4,0,2,9,6,0,0,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55809 : Forces 13 101 10 [1,4,0,2,0,6,9,0,0,7,8,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step107680 : Forces 13 101 11 [1,4,0,2,0,6,0,9,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107681 : Forces 13 101 11 [1,4,10,2,0,6,0,9,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step107682 : Forces 13 101 11 [1,4,0,2,10,6,0,9,0,7,8,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262180 : Forces 13 101 13 [1,4,0,2,0,6,10,9,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262181 : Forces 13 101 13 [1,4,12,2,0,6,10,9,0,7,8,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step262182 : Forces 13 101 13 [1,4,0,2,12,6,10,9,0,7,8,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step262183 : Forces 13 101 13 [1,4,0,2,0,6,10,9,12,7,8,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step173925 : Forces 13 101 12 [1,4,0,2,0,6,10,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step262180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262181⟩, True.intro⟩, step262182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107683 : Forces 13 101 11 [1,4,0,2,0,6,10,9,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step173925
  decide +kernel

theorem step107684 : Forces 13 101 11 [1,4,0,2,0,6,0,9,10,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step55810 : Forces 13 101 10 [1,4,0,2,0,6,0,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step107680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107681⟩, True.intro⟩, step107682⟩, True.intro⟩, step107683⟩, True.intro⟩, step107684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55811 : Forces 13 101 10 [1,4,0,2,0,6,0,0,9,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25213 : Forces 13 101 9 [1,4,0,2,0,6,0,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step55806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55807⟩, True.intro⟩, step55808⟩, True.intro⟩, step55809⟩, step55810⟩, step55811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11400 : Forces 13 101 8 [1,4,0,2,0,6,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step25207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25208⟩, True.intro⟩, step25209⟩, True.intro⟩, step25210⟩, step25211⟩, step25212⟩, True.intro⟩, step25213⟩, True.intro⟩
  decide +kernel

theorem step25214 : Forces 13 101 9 [1,4,0,2,0,6,0,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25215 : Forces 13 101 9 [1,4,8,2,0,6,0,0,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25216 : Forces 13 101 9 [1,4,0,2,8,6,0,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step55812 : Forces 13 101 10 [1,4,0,2,0,6,8,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55813 : Forces 13 101 10 [1,4,9,2,0,6,8,0,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step55814 : Forces 13 101 10 [1,4,0,2,9,6,8,0,0,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0x19657250710830841442082c518828c2),(555,p 0x6595c941c420c2c518828c2),(1111,p 0xaa64210)] ?_
  decide +kernel

theorem step173926 : Forces 13 101 12 [1,4,0,2,0,6,8,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173927 : Forces 13 101 12 [1,4,11,2,0,6,8,9,0,0,7,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step173928 : Forces 13 101 12 [1,4,0,2,11,6,8,9,0,0,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step262184 : Forces 13 101 13 [1,4,0,2,0,6,8,9,11,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262185 : Forces 13 101 13 [1,4,12,2,0,6,8,9,11,0,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262186 : Forces 13 101 13 [1,4,0,2,12,6,8,9,11,0,7,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step262187 : Forces 13 101 13 [1,4,0,2,0,6,8,9,11,12,7,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step173929 : Forces 13 101 12 [1,4,0,2,0,6,8,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step262184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262185⟩, True.intro⟩, step262186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262188 : Forces 13 101 13 [1,4,0,2,0,6,8,9,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262189 : Forces 13 101 13 [1,4,12,2,0,6,8,9,0,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262190 : Forces 13 101 13 [1,4,0,2,12,6,8,9,0,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step262191 : Forces 13 101 13 [1,4,0,2,0,6,8,9,12,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step173930 : Forces 13 101 12 [1,4,0,2,0,6,8,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step262188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262189⟩, True.intro⟩, step262190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107685 : Forces 13 101 11 [1,4,0,2,0,6,8,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step173926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173927⟩, True.intro⟩, step173928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173929⟩, step173930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55815 : Forces 13 101 10 [1,4,0,2,0,6,8,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107685
  decide +kernel

theorem step55816 : Forces 13 101 10 [1,4,0,2,0,6,8,0,9,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step173931 : Forces 13 101 12 [1,4,0,2,0,6,8,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step173932 : Forces 13 101 12 [1,4,11,2,0,6,8,0,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step173933 : Forces 13 101 12 [1,4,0,2,11,6,8,0,0,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step173934 : Forces 13 101 12 [1,4,0,2,0,6,8,11,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173935 : Forces 13 101 12 [1,4,0,2,0,6,8,0,11,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step107686 : Forces 13 101 11 [1,4,0,2,0,6,8,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step173931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173932⟩, True.intro⟩, step173933⟩, True.intro⟩, True.intro⟩, step173934⟩, step173935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55817 : Forces 13 101 10 [1,4,0,2,0,6,8,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107686
  decide +kernel

theorem step25217 : Forces 13 101 9 [1,4,0,2,0,6,8,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step55812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55813⟩, True.intro⟩, step55814⟩, True.intro⟩, True.intro⟩, step55815⟩, step55816⟩, step55817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55818 : Forces 13 101 10 [1,4,0,2,0,6,0,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55819 : Forces 13 101 10 [1,4,9,2,0,6,0,8,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step55820 : Forces 13 101 10 [1,4,0,2,9,6,0,8,0,0,7,3] [] Required := by
  refine priced 40 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964b4a0990730739439c82c518828c2),(1,p 0x196494a0890730739439c82c418820c2),(1,p 0x5c94a439ce),(4,p 0x5494a439ce)] ?_
  decide +kernel

theorem step173936 : Forces 13 101 12 [1,4,0,2,0,6,9,8,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173937 : Forces 13 101 12 [1,4,11,2,0,6,9,8,0,0,7,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step173938 : Forces 13 101 12 [1,4,0,2,11,6,9,8,0,0,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step262192 : Forces 13 101 13 [1,4,0,2,0,6,9,8,11,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262193 : Forces 13 101 13 [1,4,12,2,0,6,9,8,11,0,7,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262194 : Forces 13 101 13 [1,4,0,2,12,6,9,8,11,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262195 : Forces 13 101 13 [1,4,0,2,0,6,9,8,11,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step173939 : Forces 13 101 12 [1,4,0,2,0,6,9,8,11,0,7,3] [] Required := by
  refine splitGap ?_ step262192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262193⟩, True.intro⟩, step262194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262196 : Forces 13 101 13 [1,4,0,2,0,6,9,8,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262197 : Forces 13 101 13 [1,4,12,2,0,6,9,8,0,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262198 : Forces 13 101 13 [1,4,0,2,12,6,9,8,0,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step262199 : Forces 13 101 13 [1,4,0,2,0,6,9,8,12,11,7,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step173940 : Forces 13 101 12 [1,4,0,2,0,6,9,8,0,11,7,3] [] Required := by
  refine splitGap ?_ step262196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262197⟩, True.intro⟩, step262198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107687 : Forces 13 101 11 [1,4,0,2,0,6,9,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step173936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173937⟩, True.intro⟩, step173938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173939⟩, step173940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55821 : Forces 13 101 10 [1,4,0,2,0,6,9,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107687
  decide +kernel

theorem step173941 : Forces 13 101 12 [1,4,0,2,0,6,0,8,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173942 : Forces 13 101 12 [1,4,11,2,0,6,0,8,9,0,7,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step173943 : Forces 13 101 12 [1,4,0,2,11,6,0,8,9,0,7,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step173944 : Forces 13 101 12 [1,4,0,2,0,6,11,8,9,0,7,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step262200 : Forces 13 101 13 [1,4,0,2,0,6,0,8,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262201 : Forces 13 101 13 [1,4,12,2,0,6,0,8,9,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262202 : Forces 13 101 13 [1,4,0,2,12,6,0,8,9,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step262203 : Forces 13 101 13 [1,4,0,2,0,6,12,8,9,11,7,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step173945 : Forces 13 101 12 [1,4,0,2,0,6,0,8,9,11,7,3] [] Required := by
  refine splitGap ?_ step262200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262201⟩, True.intro⟩, step262202⟩, True.intro⟩, step262203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107688 : Forces 13 101 11 [1,4,0,2,0,6,0,8,9,0,7,3] [] Required := by
  refine splitGap ?_ step173941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173942⟩, True.intro⟩, step173943⟩, True.intro⟩, step173944⟩, True.intro⟩, True.intro⟩, step173945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55822 : Forces 13 101 10 [1,4,0,2,0,6,0,8,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107688
  decide +kernel

theorem step173946 : Forces 13 101 12 [1,4,0,2,0,6,0,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173947 : Forces 13 101 12 [1,4,11,2,0,6,0,8,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step173948 : Forces 13 101 12 [1,4,0,2,11,6,0,8,0,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step173949 : Forces 13 101 12 [1,4,0,2,0,6,11,8,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173950 : Forces 13 101 12 [1,4,0,2,0,6,0,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107689 : Forces 13 101 11 [1,4,0,2,0,6,0,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step173946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173947⟩, True.intro⟩, step173948⟩, True.intro⟩, step173949⟩, True.intro⟩, step173950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55823 : Forces 13 101 10 [1,4,0,2,0,6,0,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107689
  decide +kernel

theorem step25218 : Forces 13 101 9 [1,4,0,2,0,6,0,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step55818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55819⟩, True.intro⟩, step55820⟩, True.intro⟩, step55821⟩, True.intro⟩, step55822⟩, step55823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55824 : Forces 13 101 10 [1,4,0,2,0,6,0,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55825 : Forces 13 101 10 [1,4,9,2,0,6,0,0,8,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce61a2948)] ?_
  decide +kernel

theorem step55826 : Forces 13 101 10 [1,4,0,2,9,6,0,0,8,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932a92730839441c834518828c2),(714,p 0x1931492e990730739439c82c518828c2),(715,p 0x294a2239ce),(357,p 0x39ce)] ?_
  decide +kernel

theorem step55827 : Forces 13 101 10 [1,4,0,2,0,6,9,0,8,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step173951 : Forces 13 101 12 [1,4,0,2,0,6,0,9,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173952 : Forces 13 101 12 [1,4,11,2,0,6,0,9,8,0,7,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step173953 : Forces 13 101 12 [1,4,0,2,11,6,0,9,8,0,7,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step173954 : Forces 13 101 12 [1,4,0,2,0,6,11,9,8,0,7,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step262204 : Forces 13 101 13 [1,4,0,2,0,6,0,9,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262205 : Forces 13 101 13 [1,4,12,2,0,6,0,9,8,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262206 : Forces 13 101 13 [1,4,0,2,12,6,0,9,8,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step262207 : Forces 13 101 13 [1,4,0,2,0,6,12,9,8,11,7,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173955 : Forces 13 101 12 [1,4,0,2,0,6,0,9,8,11,7,3] [] Required := by
  refine splitGap ?_ step262204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262205⟩, True.intro⟩, step262206⟩, True.intro⟩, step262207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107690 : Forces 13 101 11 [1,4,0,2,0,6,0,9,8,0,7,3] [] Required := by
  refine splitGap ?_ step173951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173952⟩, True.intro⟩, step173953⟩, True.intro⟩, step173954⟩, True.intro⟩, True.intro⟩, step173955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55828 : Forces 13 101 10 [1,4,0,2,0,6,0,9,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107690
  decide +kernel

theorem step173956 : Forces 13 101 12 [1,4,0,2,0,6,0,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173957 : Forces 13 101 12 [1,4,11,2,0,6,0,0,8,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step173958 : Forces 13 101 12 [1,4,0,2,11,6,0,0,8,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step173959 : Forces 13 101 12 [1,4,0,2,0,6,11,0,8,9,7,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step173960 : Forces 13 101 12 [1,4,0,2,0,6,0,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107691 : Forces 13 101 11 [1,4,0,2,0,6,0,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step173956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173957⟩, True.intro⟩, step173958⟩, True.intro⟩, step173959⟩, step173960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55829 : Forces 13 101 10 [1,4,0,2,0,6,0,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107691
  decide +kernel

theorem step25219 : Forces 13 101 9 [1,4,0,2,0,6,0,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step55824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55825⟩, True.intro⟩, step55826⟩, True.intro⟩, step55827⟩, step55828⟩, True.intro⟩, step55829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55830 : Forces 13 101 10 [1,4,0,2,0,6,0,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55831 : Forces 13 101 10 [1,4,9,2,0,6,0,0,0,8,7,3] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step55832 : Forces 13 101 10 [1,4,0,2,9,6,0,0,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55833 : Forces 13 101 10 [1,4,0,2,0,6,9,0,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step173961 : Forces 13 101 12 [1,4,0,2,0,6,0,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173962 : Forces 13 101 12 [1,4,11,2,0,6,0,9,0,8,7,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step173963 : Forces 13 101 12 [1,4,0,2,11,6,0,9,0,8,7,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step262208 : Forces 13 101 13 [1,4,0,2,0,6,11,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262209 : Forces 13 101 13 [1,4,12,2,0,6,11,9,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step262210 : Forces 13 101 13 [1,4,0,2,12,6,11,9,0,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step262211 : Forces 13 101 13 [1,4,0,2,0,6,11,9,12,8,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step173964 : Forces 13 101 12 [1,4,0,2,0,6,11,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step262208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262209⟩, True.intro⟩, step262210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262212 : Forces 13 101 13 [1,4,0,2,0,6,0,9,11,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262213 : Forces 13 101 13 [1,4,12,2,0,6,0,9,11,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step262214 : Forces 13 101 13 [1,4,0,2,12,6,0,9,11,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step262215 : Forces 13 101 13 [1,4,0,2,0,6,12,9,11,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step173965 : Forces 13 101 12 [1,4,0,2,0,6,0,9,11,8,7,3] [] Required := by
  refine splitGap ?_ step262212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262213⟩, True.intro⟩, step262214⟩, True.intro⟩, step262215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107692 : Forces 13 101 11 [1,4,0,2,0,6,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step173961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173962⟩, True.intro⟩, step173963⟩, True.intro⟩, step173964⟩, True.intro⟩, step173965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55834 : Forces 13 101 10 [1,4,0,2,0,6,0,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step107692
  decide +kernel

theorem step173966 : Forces 13 101 12 [1,4,0,2,0,6,0,0,9,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173967 : Forces 13 101 12 [1,4,11,2,0,6,0,0,9,8,7,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step173968 : Forces 13 101 12 [1,4,0,2,11,6,0,0,9,8,7,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step173969 : Forces 13 101 12 [1,4,0,2,0,6,11,0,9,8,7,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step262216 : Forces 13 101 13 [1,4,0,2,0,6,0,11,9,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262217 : Forces 13 101 13 [1,4,12,2,0,6,0,11,9,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step262218 : Forces 13 101 13 [1,4,0,2,12,6,0,11,9,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step262219 : Forces 13 101 13 [1,4,0,2,0,6,12,11,9,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step173970 : Forces 13 101 12 [1,4,0,2,0,6,0,11,9,8,7,3] [] Required := by
  refine splitGap ?_ step262216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262217⟩, True.intro⟩, step262218⟩, True.intro⟩, step262219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107693 : Forces 13 101 11 [1,4,0,2,0,6,0,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step173966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173967⟩, True.intro⟩, step173968⟩, True.intro⟩, step173969⟩, step173970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55835 : Forces 13 101 10 [1,4,0,2,0,6,0,0,9,8,7,3] [] Required := by
  refine advance 10 12 ?_ step107693
  decide +kernel

theorem step25220 : Forces 13 101 9 [1,4,0,2,0,6,0,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step55830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55831⟩, True.intro⟩, step55832⟩, True.intro⟩, step55833⟩, step55834⟩, step55835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11401 : Forces 13 101 8 [1,4,0,2,0,6,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step25214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25215⟩, True.intro⟩, step25216⟩, True.intro⟩, step25217⟩, step25218⟩, step25219⟩, step25220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11402 : Forces 13 101 8 [1,4,0,2,0,0,6,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step11403 : Forces 13 101 8 [1,4,7,2,0,0,6,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step11404 : Forces 13 101 8 [1,4,0,2,7,0,6,0,0,0,0,3] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step25221 : Forces 13 101 9 [1,4,0,2,0,7,6,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step25222 : Forces 13 101 9 [1,4,8,2,0,7,6,0,0,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step25223 : Forces 13 101 9 [1,4,0,2,8,7,6,0,0,0,0,3] [] Required := by
  refine priced 15 [(1,p 0x6596592d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step55836 : Forces 13 101 10 [1,4,0,2,0,7,6,8,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step55837 : Forces 13 101 10 [1,4,9,2,0,7,6,8,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step55838 : Forces 13 101 10 [1,4,0,2,9,7,6,8,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step55839 : Forces 13 101 10 [1,4,0,2,0,7,6,8,9,0,0,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step55840 : Forces 13 101 10 [1,4,0,2,0,7,6,8,0,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step107694 : Forces 13 101 11 [1,4,0,2,0,7,6,8,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107695 : Forces 13 101 11 [1,4,10,2,0,7,6,8,0,0,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107696 : Forces 13 101 11 [1,4,0,2,10,7,6,8,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107697 : Forces 13 101 11 [1,4,0,2,0,7,6,8,10,0,9,3] [] Required := by
  refine priced 10005 [(159,p 0xc98a48c520628e29462649483c718838c2),(952,p 0x32629229481e394824418820c2),(318,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step173971 : Forces 13 101 12 [1,4,0,2,0,7,6,8,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173972 : Forces 13 101 12 [1,4,11,2,0,7,6,8,0,10,9,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step173973 : Forces 13 101 12 [1,4,0,2,11,7,6,8,0,10,9,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step173974 : Forces 13 101 12 [1,4,0,2,0,7,6,8,11,10,9,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107698 : Forces 13 101 11 [1,4,0,2,0,7,6,8,0,10,9,3] [] Required := by
  refine splitGap ?_ step173971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173972⟩, True.intro⟩, step173973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55841 : Forces 13 101 10 [1,4,0,2,0,7,6,8,0,0,9,3] [] Required := by
  refine splitGap ?_ step107694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107695⟩, True.intro⟩, step107696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107697⟩, step107698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25224 : Forces 13 101 9 [1,4,0,2,0,7,6,8,0,0,0,3] [] Required := by
  refine splitGap ?_ step55836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55837⟩, True.intro⟩, step55838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55839⟩, step55840⟩, step55841⟩, True.intro⟩
  decide +kernel

theorem step25225 : Forces 13 101 9 [1,4,0,2,0,7,6,0,8,0,0,3] [] Required := by
  refine priced 10002 [(204,p 0x65931492a520e25062239483c618830c2),(1020,p 0x65931492a4a0e25061e394824418820c2),(205,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55842 : Forces 13 101 10 [1,4,0,2,0,7,6,0,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55843 : Forces 13 101 10 [1,4,9,2,0,7,6,0,0,8,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step55844 : Forces 13 101 10 [1,4,0,2,9,7,6,0,0,8,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step55845 : Forces 13 101 10 [1,4,0,2,0,7,6,9,0,8,0,3] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step55846 : Forces 13 101 10 [1,4,0,2,0,7,6,0,9,8,0,3] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step107699 : Forces 13 101 11 [1,4,0,2,0,7,6,0,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107700 : Forces 13 101 11 [1,4,10,2,0,7,6,0,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107701 : Forces 13 101 11 [1,4,0,2,10,7,6,0,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step173975 : Forces 13 101 12 [1,4,0,2,0,7,6,10,0,8,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173976 : Forces 13 101 12 [1,4,11,2,0,7,6,10,0,8,9,3] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step173977 : Forces 13 101 12 [1,4,0,2,11,7,6,10,0,8,9,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step173978 : Forces 13 101 12 [1,4,0,2,0,7,6,10,11,8,9,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step107702 : Forces 13 101 11 [1,4,0,2,0,7,6,10,0,8,9,3] [] Required := by
  refine splitGap ?_ step173975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173976⟩, True.intro⟩, step173977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107703 : Forces 13 101 11 [1,4,0,2,0,7,6,0,10,8,9,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55847 : Forces 13 101 10 [1,4,0,2,0,7,6,0,0,8,9,3] [] Required := by
  refine splitGap ?_ step107699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107700⟩, True.intro⟩, step107701⟩, True.intro⟩, True.intro⟩, step107702⟩, step107703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25226 : Forces 13 101 9 [1,4,0,2,0,7,6,0,0,8,0,3] [] Required := by
  refine splitGap ?_ step55842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55843⟩, True.intro⟩, step55844⟩, True.intro⟩, True.intro⟩, step55845⟩, step55846⟩, True.intro⟩, step55847⟩, True.intro⟩
  decide +kernel

theorem step55848 : Forces 13 101 10 [1,4,0,2,0,7,6,0,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55849 : Forces 13 101 10 [1,4,9,2,0,7,6,0,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55850 : Forces 13 101 10 [1,4,0,2,9,7,6,0,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107704 : Forces 13 101 11 [1,4,0,2,0,7,6,9,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107705 : Forces 13 101 11 [1,4,10,2,0,7,6,9,0,0,8,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107706 : Forces 13 101 11 [1,4,0,2,10,7,6,9,0,0,8,3] [] Required := by
  refine priced 10001 [(417,p 0x32c96940949c4a4c34518828c2),(833,p 0x196494a04a4e2c418820c2),(1250,p 0x2a4a52),(417,p 0x5294)] ?_
  decide +kernel

theorem step107707 : Forces 13 101 11 [1,4,0,2,0,7,6,9,10,0,8,3] [] Required := by
  refine priced 10005 [(159,p 0xc98a48c520628e29462649483c718838c2),(952,p 0x32629229481e394824418820c2),(318,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step262220 : Forces 13 101 13 [1,4,0,2,0,7,6,9,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262221 : Forces 13 101 13 [1,4,12,2,0,7,6,9,0,10,8,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262222 : Forces 13 101 13 [1,4,0,2,12,7,6,9,0,10,8,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step262223 : Forces 13 101 13 [1,4,0,2,0,7,6,9,12,10,8,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step173979 : Forces 13 101 12 [1,4,0,2,0,7,6,9,0,10,8,3] [] Required := by
  refine splitGap ?_ step262220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262221⟩, True.intro⟩, step262222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107708 : Forces 13 101 11 [1,4,0,2,0,7,6,9,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step173979
  decide +kernel

theorem step55851 : Forces 13 101 10 [1,4,0,2,0,7,6,9,0,0,8,3] [] Required := by
  refine splitGap ?_ step107704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107705⟩, True.intro⟩, step107706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107707⟩, step107708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55852 : Forces 13 101 10 [1,4,0,2,0,7,6,0,9,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step107709 : Forces 13 101 11 [1,4,0,2,0,7,6,0,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107710 : Forces 13 101 11 [1,4,10,2,0,7,6,0,0,9,8,3] [] Required := by
  refine collision 0 4 9 11 17 ?_
  decide +kernel

theorem step107711 : Forces 13 101 11 [1,4,0,2,10,7,6,0,0,9,8,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step262224 : Forces 13 101 13 [1,4,0,2,0,7,6,10,0,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262225 : Forces 13 101 13 [1,4,12,2,0,7,6,10,0,9,8,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step262226 : Forces 13 101 13 [1,4,0,2,12,7,6,10,0,9,8,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step262227 : Forces 13 101 13 [1,4,0,2,0,7,6,10,12,9,8,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step173980 : Forces 13 101 12 [1,4,0,2,0,7,6,10,0,9,8,3] [] Required := by
  refine splitGap ?_ step262224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262225⟩, True.intro⟩, step262226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107712 : Forces 13 101 11 [1,4,0,2,0,7,6,10,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step173980
  decide +kernel

theorem step107713 : Forces 13 101 11 [1,4,0,2,0,7,6,0,10,9,8,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55853 : Forces 13 101 10 [1,4,0,2,0,7,6,0,0,9,8,3] [] Required := by
  refine splitGap ?_ step107709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107710⟩, True.intro⟩, step107711⟩, True.intro⟩, True.intro⟩, step107712⟩, step107713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25227 : Forces 13 101 9 [1,4,0,2,0,7,6,0,0,0,8,3] [] Required := by
  refine splitGap ?_ step55848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55849⟩, True.intro⟩, step55850⟩, True.intro⟩, True.intro⟩, step55851⟩, step55852⟩, step55853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11405 : Forces 13 101 8 [1,4,0,2,0,7,6,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step25221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25222⟩, True.intro⟩, step25223⟩, True.intro⟩, True.intro⟩, step25224⟩, step25225⟩, step25226⟩, step25227⟩, True.intro⟩
  decide +kernel

end Pure13L101
