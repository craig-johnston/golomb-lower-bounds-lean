import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12221 : Forces 13 101 8 [1,5,0,0,0,2,0,0,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step12222 : Forces 13 101 8 [1,5,7,0,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 10000 [(392,p 0xc98b51965528e62278c41862083102),(294,p 0xc98b51955120e61e68841842082102),(294,p 0xc98b51555120e61e68841842082102),(393,p 0x3262d45534483986922106),(588,p 0xc98b51544f1ce61a2108)] ?_
  decide +kernel

theorem step26757 : Forces 13 101 9 [1,5,0,7,0,2,0,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26758 : Forces 13 101 9 [1,5,8,7,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step26759 : Forces 13 101 9 [1,5,0,7,8,2,0,0,0,4,0,3] [] Required := by
  refine priced 10006 [(79,p 0x64c5a8cb2c96730a39449c83c718838c2),(735,p 0x64c5a8cb2992730839439c834618830c2),(866,p 0x192d6a2689e39cc),(289,p 0x316b264210),(78,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step58273 : Forces 13 101 10 [1,5,0,7,0,2,8,0,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step58274 : Forces 13 101 10 [1,5,9,7,0,2,8,0,0,4,0,3] [] Required := by
  refine priced 10000 [(210,p 0x3262d465729071483111ca40e51862883142),(567,p 0x64c5a8caa4a0e25061e3148),(336,p 0x64c5a8ba6420e21061e3148),(736,p 0x19316a2a8908388418394a),(168,p 0x325ad4548420314a)] ?_
  decide +kernel

theorem step58275 : Forces 13 101 10 [1,5,0,7,9,2,8,0,0,4,0,3] [] Required := by
  refine priced 10002 [(833,p 0x19316a32a928389418420a24418820c2),(834,p 0xc98b5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step58276 : Forces 13 101 10 [1,5,0,7,0,2,8,9,0,4,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(167,p 0x3262d464a4a04a4e25261e314824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step58277 : Forces 13 101 10 [1,5,0,7,0,2,8,0,9,4,0,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step58278 : Forces 13 101 10 [1,5,0,7,0,2,8,0,0,4,9,3] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step26760 : Forces 13 101 9 [1,5,0,7,0,2,8,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step58273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58274⟩, True.intro⟩, step58275⟩, True.intro⟩, True.intro⟩, step58276⟩, step58277⟩, True.intro⟩, step58278⟩, True.intro⟩
  decide +kernel

theorem step58279 : Forces 13 101 10 [1,5,0,7,0,2,0,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58280 : Forces 13 101 10 [1,5,9,7,0,2,0,8,0,4,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58281 : Forces 13 101 10 [1,5,0,7,9,2,0,8,0,4,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110583 : Forces 13 101 11 [1,5,0,7,0,2,9,8,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step110584 : Forces 13 101 11 [1,5,10,7,0,2,9,8,0,4,0,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step110585 : Forces 13 101 11 [1,5,0,7,10,2,9,8,0,4,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step110586 : Forces 13 101 11 [1,5,0,7,0,2,9,8,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step110587 : Forces 13 101 11 [1,5,0,7,0,2,9,8,0,4,10,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step58282 : Forces 13 101 10 [1,5,0,7,0,2,9,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step110583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110584⟩, True.intro⟩, step110585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110586⟩, True.intro⟩, step110587⟩, True.intro⟩
  decide +kernel

theorem step58283 : Forces 13 101 10 [1,5,0,7,0,2,0,8,9,4,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110588 : Forces 13 101 11 [1,5,0,7,0,2,0,8,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110589 : Forces 13 101 11 [1,5,10,7,0,2,0,8,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step110590 : Forces 13 101 11 [1,5,0,7,10,2,0,8,0,4,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110591 : Forces 13 101 11 [1,5,0,7,0,2,10,8,0,4,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110592 : Forces 13 101 11 [1,5,0,7,0,2,0,8,10,4,9,3] [] Required := by
  refine priced 9999 [(222,p 0x1524e622414834618830c2),(445,p 0x1324e622394834418820c2),(222,p 0x1324e61e314834418820c2),(333,p 0x1324e61a314824418820c2)] ?_
  decide +kernel

theorem step58284 : Forces 13 101 10 [1,5,0,7,0,2,0,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step110588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110589⟩, True.intro⟩, step110590⟩, True.intro⟩, step110591⟩, True.intro⟩, step110592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26761 : Forces 13 101 9 [1,5,0,7,0,2,0,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step58279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58280⟩, True.intro⟩, step58281⟩, True.intro⟩, step58282⟩, True.intro⟩, step58283⟩, True.intro⟩, step58284⟩, True.intro⟩
  decide +kernel

theorem step26762 : Forces 13 101 9 [1,5,0,7,0,2,0,0,8,4,0,3] [] Required := by
  refine priced 10002 [(109,p 0x64c5a862d265930e626414834618830c2),(108,p 0x64c5a862d265528e626414834618830c2),(218,p 0x64c5a862d255120e61e394824418820c2),(869,p 0x64c5a862d255120e61e314824418820c2),(218,p 0x64c5a862d255120e61e314824318818c2)] ?_
  decide +kernel

theorem step58285 : Forces 13 101 10 [1,5,0,7,0,2,0,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58286 : Forces 13 101 10 [1,5,9,7,0,2,0,0,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step58287 : Forces 13 101 10 [1,5,0,7,9,2,0,0,0,4,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58288 : Forces 13 101 10 [1,5,0,7,0,2,9,0,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110593 : Forces 13 101 11 [1,5,0,7,0,2,0,9,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110594 : Forces 13 101 11 [1,5,10,7,0,2,0,9,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step110595 : Forces 13 101 11 [1,5,0,7,10,2,0,9,0,4,8,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step110596 : Forces 13 101 11 [1,5,0,7,0,2,10,9,0,4,8,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step110597 : Forces 13 101 11 [1,5,0,7,0,2,0,9,10,4,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(833,p 0x3c7398314a)] ?_
  decide +kernel

theorem step58289 : Forces 13 101 10 [1,5,0,7,0,2,0,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step110593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110594⟩, True.intro⟩, step110595⟩, True.intro⟩, step110596⟩, True.intro⟩, step110597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58290 : Forces 13 101 10 [1,5,0,7,0,2,0,0,9,4,8,3] [] Required := by
  refine priced 10000 [(645,p 0x5d320e61e394824418820c2),(968,p 0x55120e61e314824418820c2),(322,p 0x99e39cc34629018c6)] ?_
  decide +kernel

theorem step26763 : Forces 13 101 9 [1,5,0,7,0,2,0,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step58285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58286⟩, True.intro⟩, step58287⟩, True.intro⟩, step58288⟩, step58289⟩, step58290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12223 : Forces 13 101 8 [1,5,0,7,0,2,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step26757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26758⟩, True.intro⟩, step26759⟩, True.intro⟩, step26760⟩, step26761⟩, step26762⟩, True.intro⟩, step26763⟩, True.intro⟩
  decide +kernel

theorem step26764 : Forces 13 101 9 [1,5,0,0,7,2,0,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step26765 : Forces 13 101 9 [1,5,8,0,7,2,0,0,0,4,0,3] [] Required := by
  refine priced 10000 [(508,p 0x64c5a8cb2a94730939478c41862083102),(170,p 0x64c5a8cae992730839478c41862083102),(339,p 0x3262d45533c73982108),(847,p 0x3262d44d13c73982108)] ?_
  decide +kernel

theorem step26766 : Forces 13 101 9 [1,5,0,8,7,2,0,0,0,4,0,3] [] Required := by
  refine priced 10006 [(79,p 0x64c5a8cb2c96730a39449c83c718838c2),(735,p 0x64c5a8cb2992730839439c834618830c2),(866,p 0x192d6a2689e39cc),(289,p 0x316b264210),(78,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step26767 : Forces 13 101 9 [1,5,0,0,7,2,8,0,0,4,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step110598 : Forces 13 101 11 [1,5,0,0,7,2,0,8,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step110599 : Forces 13 101 11 [1,5,10,0,7,2,0,8,0,4,0,3] [] Required := by
  refine priced 84 [(1,p 0x3262d464c4a0a94730939488e41862083102),(5,p 0x3262d464c4a0a94730939478c41862083102),(2,p 0x3262d45494a089073073942908)] ?_
  decide +kernel

theorem step110600 : Forces 13 101 11 [1,5,0,10,7,2,0,8,0,4,0,3] [] Required := by
  refine priced 14 [(1,p 0x3262d464c4a0a94730939441c83c618830c2)] ?_
  decide +kernel

theorem step110601 : Forces 13 101 11 [1,5,0,0,7,2,10,8,0,4,0,3] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e292614929134618830c2),(769,p 0x64c5a8a92940d24318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step110602 : Forces 13 101 11 [1,5,0,0,7,2,0,8,10,4,0,3] [] Required := by
  refine priced 9999 [(645,p 0x3262d4316918b41528e612728f34618830c2),(323,p 0x19316a18b49120e60e728d24318818c2),(322,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177662 : Forces 13 101 12 [1,5,0,0,7,2,0,8,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177663 : Forces 13 101 12 [1,5,11,0,7,2,0,8,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step177664 : Forces 13 101 12 [1,5,0,11,7,2,0,8,0,4,10,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177665 : Forces 13 101 12 [1,5,0,0,7,2,11,8,0,4,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step177666 : Forces 13 101 12 [1,5,0,0,7,2,0,8,11,4,10,3] [] Required := by
  refine priced 10 [(1,p 0x1120e60e728d24418820c2),(1,p 0x1120e60e728d24318818c2)] ?_
  decide +kernel

theorem step110603 : Forces 13 101 11 [1,5,0,0,7,2,0,8,0,4,10,3] [] Required := by
  refine splitGap ?_ step177662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177663⟩, step177664⟩, True.intro⟩, True.intro⟩, step177665⟩, True.intro⟩, step177666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58291 : Forces 13 101 10 [1,5,0,0,7,2,0,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step110598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110599⟩, step110600⟩, True.intro⟩, True.intro⟩, step110601⟩, True.intro⟩, step110602⟩, True.intro⟩, step110603⟩, True.intro⟩
  decide +kernel

theorem step26768 : Forces 13 101 9 [1,5,0,0,7,2,0,8,0,4,0,3] [] Required := by
  refine advance 4 6 ?_ step58291
  decide +kernel

theorem step26769 : Forces 13 101 9 [1,5,0,0,7,2,0,0,8,4,0,3] [] Required := by
  refine priced 9997 [(65,p 0x64c5a862d265528e614728f3c618830c2),(519,p 0x64c5a862d265524e612728f34618830c2),(390,p 0x64c5a862d25511ce60e728d1c318818c2),(65,p 0x64c5a862d25511ce60e728b1c318818c2),(519,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step26770 : Forces 13 101 9 [1,5,0,0,7,2,0,0,0,4,8,3] [] Required := by
  refine priced 10000 [(769,p 0x1955120e60e728d24318818c2),(769,p 0x154d11ce60e728d1c318818c2),(1539,p 0xaa278e730d1c318818c2),(2308,p 0x4210)] ?_
  decide +kernel

theorem step12224 : Forces 13 101 8 [1,5,0,0,7,2,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step26764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26765⟩, step26766⟩, True.intro⟩, True.intro⟩, step26767⟩, step26768⟩, step26769⟩, True.intro⟩, step26770⟩, True.intro⟩
  decide +kernel

theorem step26771 : Forces 13 101 9 [1,5,0,0,0,2,7,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step26772 : Forces 13 101 9 [1,5,8,0,0,2,7,0,0,4,0,3] [] Required := by
  refine priced 9998 [(193,p 0x64c5a8cb2520e29062678e41862083102),(801,p 0x64c5a8caa420e21061e68841842082102),(180,p 0x64c5a8aa6420e21061e68841842082102),(677,p 0x19316a2a99083884187922106),(55,p 0xc98b51521081e2108)] ?_
  decide +kernel

theorem step110604 : Forces 13 101 11 [1,5,0,8,0,2,7,0,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step110605 : Forces 13 101 11 [1,5,10,8,0,2,7,0,0,4,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step110606 : Forces 13 101 11 [1,5,0,8,10,2,7,0,0,4,0,3] [] Required := by
  refine priced 4998 [(86,p 0x3262d4659310718830a4144a0844718838c2),(431,p 0xc98b5194c941c420c24418820c2),(259,p 0xc98b5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step110607 : Forces 13 101 11 [1,5,0,8,0,2,7,10,0,4,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(278,p 0x19316a324a5025271e314824418820c2),(556,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step110608 : Forces 13 101 11 [1,5,0,8,0,2,7,0,10,4,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step177667 : Forces 13 101 12 [1,5,0,8,0,2,7,0,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177668 : Forces 13 101 12 [1,5,11,8,0,2,7,0,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step177669 : Forces 13 101 12 [1,5,0,8,11,2,7,0,0,4,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step265547 : Forces 13 101 13 [1,5,0,8,0,2,7,11,0,4,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265548 : Forces 13 101 13 [1,5,12,8,0,2,7,11,0,4,10,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265549 : Forces 13 101 13 [1,5,0,8,12,2,7,11,0,4,10,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265550 : Forces 13 101 13 [1,5,0,8,0,2,7,11,12,4,10,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step177670 : Forces 13 101 12 [1,5,0,8,0,2,7,11,0,4,10,3] [] Required := by
  refine splitGap ?_ step265547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265548⟩, True.intro⟩, step265549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177671 : Forces 13 101 12 [1,5,0,8,0,2,7,0,11,4,10,3] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e250622394824418820c2),(333,p 0x264a0e21061e394824418820c2),(333,p 0x264a0e21061e314824418820c2),(334,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step110609 : Forces 13 101 11 [1,5,0,8,0,2,7,0,0,4,10,3] [] Required := by
  refine splitGap ?_ step177667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177668⟩, True.intro⟩, step177669⟩, True.intro⟩, True.intro⟩, step177670⟩, step177671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58292 : Forces 13 101 10 [1,5,0,8,0,2,7,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step110604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110605⟩, True.intro⟩, step110606⟩, True.intro⟩, True.intro⟩, step110607⟩, step110608⟩, True.intro⟩, step110609⟩, True.intro⟩
  decide +kernel

theorem step26773 : Forces 13 101 9 [1,5,0,8,0,2,7,0,0,4,0,3] [] Required := by
  refine advance 5 7 ?_ step58292
  decide +kernel

theorem step26774 : Forces 13 101 9 [1,5,0,0,8,2,7,0,0,4,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step26775 : Forces 13 101 9 [1,5,0,0,0,2,7,8,0,4,0,3] [] Required := by
  refine priced 10002 [(41,p 0x64c5a8c98940a49c524c44f24418820c2),(1143,p 0x64c5a8b94940949c4a4c44f24418820c2),(326,p 0x19316a2a4a5034924318818c2),(531,p 0x64c5a84a523491c318818c2),(530,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26776 : Forces 13 101 9 [1,5,0,0,0,2,7,0,8,4,0,3] [] Required := by
  refine priced 10000 [(96,p 0x64c5a862d264c41c620c5513c718838c2),(962,p 0x64c5a862d254941c4a0c3cf24418820c2),(192,p 0x64c5a862d24c941c420c3cd24418820c2),(481,p 0x64c5a842103c91c318818c2)] ?_
  decide +kernel

theorem step26777 : Forces 13 101 9 [1,5,0,0,0,2,7,0,0,4,8,3] [] Required := by
  refine priced 10001 [(889,p 0x1954841c420c3cd24418820c2),(667,p 0x194c841c420c3cd24318818c2),(444,p 0x1544841c420c3cb1c318818c2),(222,p 0x1544841c420c3491c318818c2),(889,p 0x84202108)] ?_
  decide +kernel

theorem step12225 : Forces 13 101 8 [1,5,0,0,0,2,7,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step26771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26772⟩, step26773⟩, step26774⟩, True.intro⟩, True.intro⟩, step26775⟩, step26776⟩, True.intro⟩, step26777⟩, True.intro⟩
  decide +kernel

theorem step26778 : Forces 13 101 9 [1,5,0,0,0,2,0,7,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58293 : Forces 13 101 10 [1,5,8,0,0,2,0,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step58294 : Forces 13 101 10 [1,5,8,9,0,2,0,7,0,4,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58295 : Forces 13 101 10 [1,5,8,0,9,2,0,7,0,4,0,3] [] Required := by
  refine priced 10002 [(682,p 0x3262d464c4a0a94730839478c41862083102),(227,p 0x64c5a852524473982108),(682,p 0x64c5a852523c73982108),(227,p 0x3262d43c73982108)] ?_
  decide +kernel

theorem step58296 : Forces 13 101 10 [1,5,8,0,0,2,9,7,0,4,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d464c4a05a4e29262689041872083902),(1724,p 0x3262d45494a06922106)] ?_
  decide +kernel

theorem step58297 : Forces 13 101 10 [1,5,8,0,0,2,0,7,9,4,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step58298 : Forces 13 101 10 [1,5,8,0,0,2,0,7,0,4,9,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step26779 : Forces 13 101 9 [1,5,8,0,0,2,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step58293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58294⟩, step58295⟩, True.intro⟩, step58296⟩, True.intro⟩, step58297⟩, True.intro⟩, step58298⟩, True.intro⟩
  decide +kernel

theorem step58299 : Forces 13 101 10 [1,5,0,8,0,2,0,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58300 : Forces 13 101 10 [1,5,9,8,0,2,0,7,0,4,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58301 : Forces 13 101 10 [1,5,0,8,9,2,0,7,0,4,0,3] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730839441c83c618830c2)] ?_
  decide +kernel

theorem step110610 : Forces 13 101 11 [1,5,0,8,0,2,9,7,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step110611 : Forces 13 101 11 [1,5,10,8,0,2,9,7,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step110612 : Forces 13 101 11 [1,5,0,8,10,2,9,7,0,4,0,3] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step110613 : Forces 13 101 11 [1,5,0,8,0,2,9,7,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step265551 : Forces 13 101 13 [1,5,0,8,0,2,9,7,0,4,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265552 : Forces 13 101 13 [1,5,12,8,0,2,9,7,0,4,10,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265553 : Forces 13 101 13 [1,5,0,8,12,2,9,7,0,4,10,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265554 : Forces 13 101 13 [1,5,0,8,0,2,9,7,12,4,10,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step177672 : Forces 13 101 12 [1,5,0,8,0,2,9,7,0,4,10,3] [] Required := by
  refine splitGap ?_ step265551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265552⟩, True.intro⟩, step265553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110614 : Forces 13 101 11 [1,5,0,8,0,2,9,7,0,4,10,3] [] Required := by
  refine advance 5 7 ?_ step177672
  decide +kernel

theorem step58302 : Forces 13 101 10 [1,5,0,8,0,2,9,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step110610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110611⟩, True.intro⟩, step110612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110613⟩, True.intro⟩, step110614⟩, True.intro⟩
  decide +kernel

theorem step58303 : Forces 13 101 10 [1,5,0,8,0,2,0,7,9,4,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110615 : Forces 13 101 11 [1,5,0,8,0,2,0,7,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110616 : Forces 13 101 11 [1,5,10,8,0,2,0,7,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step110617 : Forces 13 101 11 [1,5,0,8,10,2,0,7,0,4,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110618 : Forces 13 101 11 [1,5,0,8,0,2,10,7,0,4,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110619 : Forces 13 101 11 [1,5,0,8,0,2,0,7,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58304 : Forces 13 101 10 [1,5,0,8,0,2,0,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step110615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110616⟩, True.intro⟩, step110617⟩, True.intro⟩, step110618⟩, True.intro⟩, step110619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26780 : Forces 13 101 9 [1,5,0,8,0,2,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step58299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58300⟩, True.intro⟩, step58301⟩, True.intro⟩, step58302⟩, True.intro⟩, step58303⟩, True.intro⟩, step58304⟩, True.intro⟩
  decide +kernel

theorem step58305 : Forces 13 101 10 [1,5,0,0,8,2,0,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step58306 : Forces 13 101 10 [1,5,9,0,8,2,0,7,0,4,0,3] [] Required := by
  refine priced 10002 [(682,p 0x3262d464c4a0a94730839478c41862083102),(227,p 0x64c5a852524473982108),(682,p 0x64c5a852523c73982108),(227,p 0x3262d43c73982108)] ?_
  decide +kernel

theorem step58307 : Forces 13 101 10 [1,5,0,9,8,2,0,7,0,4,0,3] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730839441c83c618830c2)] ?_
  decide +kernel

theorem step58308 : Forces 13 101 10 [1,5,0,0,8,2,9,7,0,4,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58309 : Forces 13 101 10 [1,5,0,0,8,2,0,7,9,4,0,3] [] Required := by
  refine priced 10002 [(580,p 0x3262d4316918b41528e612728f34618830c2),(145,p 0x19316a18b49120e60e728d1c318818c2),(579,p 0xc98b50f1ce60e728d1c318818c2),(290,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177673 : Forces 13 101 12 [1,5,0,0,8,2,0,7,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177674 : Forces 13 101 12 [1,5,11,0,8,2,0,7,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177675 : Forces 13 101 12 [1,5,0,11,8,2,0,7,0,4,9,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177676 : Forces 13 101 12 [1,5,0,0,8,2,11,7,0,4,9,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step177677 : Forces 13 101 12 [1,5,0,0,8,2,0,7,11,4,9,3] [] Required := by
  refine priced 10 [(1,p 0x1120e60e728d24418820c2),(1,p 0x1120e60e728d24318818c2)] ?_
  decide +kernel

theorem step110620 : Forces 13 101 11 [1,5,0,0,8,2,0,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step177673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177674⟩, step177675⟩, True.intro⟩, True.intro⟩, step177676⟩, True.intro⟩, step177677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58310 : Forces 13 101 10 [1,5,0,0,8,2,0,7,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step110620
  decide +kernel

theorem step26781 : Forces 13 101 9 [1,5,0,0,8,2,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step58305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58306⟩, step58307⟩, True.intro⟩, True.intro⟩, step58308⟩, True.intro⟩, step58309⟩, True.intro⟩, step58310⟩, True.intro⟩
  decide +kernel

theorem step26782 : Forces 13 101 9 [1,5,0,0,0,2,8,7,0,4,0,3] [] Required := by
  refine priced 10000 [(640,p 0x64c5a8c94940a49c4a4c44f24418820c2),(493,p 0x19316a2a52503cd24418820c2),(394,p 0x19316a2a4a503cd24318818c2),(542,p 0x64c5a852523491c318818c2),(443,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26783 : Forces 13 101 9 [1,5,0,0,0,2,0,7,8,4,0,3] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(694,p 0x64c5a862d231682641cc3cd24418820c2),(104,p 0x19316a2241cc34b1c318818c2),(35,p 0x19316a2239cc34b1c318818c2),(104,p 0x19316a2239cc3491c318818c2),(35,p 0x3262d43491c318818c2)] ?_
  decide +kernel

theorem step58311 : Forces 13 101 10 [1,5,0,0,0,2,0,7,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58312 : Forces 13 101 10 [1,5,9,0,0,2,0,7,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step110621 : Forces 13 101 11 [1,5,0,9,0,2,0,7,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110622 : Forces 13 101 11 [1,5,10,9,0,2,0,7,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step110623 : Forces 13 101 11 [1,5,0,9,10,2,0,7,0,4,8,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step110624 : Forces 13 101 11 [1,5,0,9,0,2,10,7,0,4,8,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step110625 : Forces 13 101 11 [1,5,0,9,0,2,0,7,10,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58313 : Forces 13 101 10 [1,5,0,9,0,2,0,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step110621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110622⟩, True.intro⟩, step110623⟩, True.intro⟩, step110624⟩, True.intro⟩, step110625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58314 : Forces 13 101 10 [1,5,0,0,9,2,0,7,0,4,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58315 : Forces 13 101 10 [1,5,0,0,0,2,9,7,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58316 : Forces 13 101 10 [1,5,0,0,0,2,0,7,9,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26784 : Forces 13 101 9 [1,5,0,0,0,2,0,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step58311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58312⟩, step58313⟩, step58314⟩, True.intro⟩, step58315⟩, True.intro⟩, step58316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12226 : Forces 13 101 8 [1,5,0,0,0,2,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step26778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26779⟩, step26780⟩, step26781⟩, True.intro⟩, step26782⟩, True.intro⟩, step26783⟩, True.intro⟩, step26784⟩, True.intro⟩
  decide +kernel

theorem step12227 : Forces 13 101 8 [1,5,0,0,0,2,0,0,7,4,0,3] [] Required := by
  refine priced 10005 [(233,p 0xc98b50c5a4caa51cc4cf34618830c2),(465,p 0xc98b50c5a4aa641cc3cd24418820c2),(407,p 0xc98b50c5a4aa241cc3cd24418820c2),(407,p 0xc98b50c5a4aa241cc3cd24318818c2),(116,p 0x64c5a889e39cc3c91c318818c2)] ?_
  decide +kernel

theorem step26785 : Forces 13 101 9 [1,5,0,0,0,2,0,0,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26786 : Forces 13 101 9 [1,5,8,0,0,2,0,0,0,4,7,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step58317 : Forces 13 101 10 [1,5,0,8,0,2,0,0,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58318 : Forces 13 101 10 [1,5,9,8,0,2,0,0,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step58319 : Forces 13 101 10 [1,5,0,8,9,2,0,0,0,4,7,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step58320 : Forces 13 101 10 [1,5,0,8,0,2,9,0,0,4,7,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step265555 : Forces 13 101 13 [1,5,0,8,0,2,0,9,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265556 : Forces 13 101 13 [1,5,12,8,0,2,0,9,0,4,7,3] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e3148)] ?_
  decide +kernel

theorem step265557 : Forces 13 101 13 [1,5,0,8,12,2,0,9,0,4,7,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265558 : Forces 13 101 13 [1,5,0,8,0,2,12,9,0,4,7,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265559 : Forces 13 101 13 [1,5,0,8,0,2,0,9,12,4,7,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step177678 : Forces 13 101 12 [1,5,0,8,0,2,0,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step265555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265556⟩, True.intro⟩, step265557⟩, True.intro⟩, step265558⟩, True.intro⟩, step265559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110626 : Forces 13 101 11 [1,5,0,8,0,2,0,9,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step177678
  decide +kernel

theorem step58321 : Forces 13 101 10 [1,5,0,8,0,2,0,9,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step110626
  decide +kernel

theorem step58322 : Forces 13 101 10 [1,5,0,8,0,2,0,0,9,4,7,3] [] Required := by
  refine priced 10000 [(645,p 0x5d320e61e394824418820c2),(968,p 0x55120e61e314824418820c2),(322,p 0x99e39cc34629018c6)] ?_
  decide +kernel

theorem step26787 : Forces 13 101 9 [1,5,0,8,0,2,0,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step58317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58318⟩, True.intro⟩, step58319⟩, True.intro⟩, step58320⟩, step58321⟩, step58322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26788 : Forces 13 101 9 [1,5,0,0,8,2,0,0,0,4,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26789 : Forces 13 101 9 [1,5,0,0,0,2,8,0,0,4,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step58323 : Forces 13 101 10 [1,5,0,0,0,2,0,8,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58324 : Forces 13 101 10 [1,5,9,0,0,2,0,8,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step265560 : Forces 13 101 13 [1,5,0,9,0,2,0,8,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265561 : Forces 13 101 13 [1,5,12,9,0,2,0,8,0,4,7,3] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e3148)] ?_
  decide +kernel

theorem step265562 : Forces 13 101 13 [1,5,0,9,12,2,0,8,0,4,7,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265563 : Forces 13 101 13 [1,5,0,9,0,2,12,8,0,4,7,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265564 : Forces 13 101 13 [1,5,0,9,0,2,0,8,12,4,7,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step177679 : Forces 13 101 12 [1,5,0,9,0,2,0,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step265560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265561⟩, True.intro⟩, step265562⟩, True.intro⟩, step265563⟩, True.intro⟩, step265564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110627 : Forces 13 101 11 [1,5,0,9,0,2,0,8,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step177679
  decide +kernel

theorem step58325 : Forces 13 101 10 [1,5,0,9,0,2,0,8,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step110627
  decide +kernel

theorem step58326 : Forces 13 101 10 [1,5,0,0,9,2,0,8,0,4,7,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step58327 : Forces 13 101 10 [1,5,0,0,0,2,9,8,0,4,7,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step58328 : Forces 13 101 10 [1,5,0,0,0,2,0,8,9,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26790 : Forces 13 101 9 [1,5,0,0,0,2,0,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step58323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58324⟩, step58325⟩, step58326⟩, True.intro⟩, step58327⟩, True.intro⟩, step58328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26791 : Forces 13 101 9 [1,5,0,0,0,2,0,0,8,4,7,3] [] Required := by
  refine priced 9999 [(682,p 0xaa641cc3cd24418820c2),(227,p 0xaa241cc3cd24418820c2),(682,p 0xaa241cc3cd24318818c2),(227,p 0xaa239cc3cd24318818c2),(227,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step12228 : Forces 13 101 8 [1,5,0,0,0,2,0,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step26785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26786⟩, step26787⟩, step26788⟩, True.intro⟩, step26789⟩, step26790⟩, step26791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5347 : Forces 13 101 7 [1,5,0,0,0,2,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step12221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12222⟩, step12223⟩, step12224⟩, True.intro⟩, step12225⟩, step12226⟩, step12227⟩, True.intro⟩, step12228⟩, True.intro⟩
  decide +kernel

theorem step1998 : Forces 13 101 6 [1,5,0,0,0,2,0,0,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step5347
  decide +kernel

end Pure13L101
