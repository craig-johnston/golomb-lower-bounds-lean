import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36655 : Forces 13 101 9 [1,4,0,6,0,3,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36656 : Forces 13 101 9 [1,4,8,6,0,3,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(119,p 0x64c5a8caaa92731120a40e51872883942),(357,p 0xc98b51955320e61e3148),(476,p 0xc98b51555120e61a3148),(358,p 0xc98b5154d120e61a3148),(952,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step36657 : Forces 13 101 9 [1,4,0,6,8,3,0,0,0,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step77441 : Forces 13 101 10 [1,4,0,6,0,3,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step77442 : Forces 13 101 10 [1,4,9,6,0,3,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step77443 : Forces 13 101 10 [1,4,0,6,9,3,8,0,0,7,0,2] [] Required := by
  refine priced 10002 [(278,p 0x3262d4659290714830941442083c718838c2),(694,p 0xc98b5194c941c420c24418820c2),(417,p 0xc98b5154c841c420c24318818c2),(972,p 0x316b264210)] ?_
  decide +kernel

theorem step137644 : Forces 13 101 11 [1,4,0,6,0,3,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137645 : Forces 13 101 11 [1,4,10,6,0,3,8,9,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step137646 : Forces 13 101 11 [1,4,0,6,10,3,8,9,0,7,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step137647 : Forces 13 101 11 [1,4,0,6,0,3,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step137648 : Forces 13 101 11 [1,4,0,6,0,3,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step77444 : Forces 13 101 10 [1,4,0,6,0,3,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step137644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137645⟩, True.intro⟩, step137646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137647⟩, True.intro⟩, step137648⟩, True.intro⟩
  decide +kernel

theorem step77445 : Forces 13 101 10 [1,4,0,6,0,3,8,0,9,7,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step77446 : Forces 13 101 10 [1,4,0,6,0,3,8,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36658 : Forces 13 101 9 [1,4,0,6,0,3,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step77441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77442⟩, True.intro⟩, step77443⟩, True.intro⟩, True.intro⟩, step77444⟩, step77445⟩, True.intro⟩, step77446⟩, True.intro⟩
  decide +kernel

theorem step77447 : Forces 13 101 10 [1,4,0,6,0,3,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77448 : Forces 13 101 10 [1,4,9,6,0,3,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77449 : Forces 13 101 10 [1,4,0,6,9,3,0,8,0,7,0,2] [] Required := by
  refine priced 51 [(3,p 0x3262d464c4a0a94730939441c83c618830c2),(1,p 0x3262d464c4a0992730839439c834618830c2),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step137649 : Forces 13 101 11 [1,4,0,6,0,3,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137650 : Forces 13 101 11 [1,4,10,6,0,3,9,8,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step137651 : Forces 13 101 11 [1,4,0,6,10,3,9,8,0,7,0,2] [] Required := by
  refine priced 21 [(1,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137652 : Forces 13 101 11 [1,4,0,6,0,3,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step137653 : Forces 13 101 11 [1,4,0,6,0,3,9,8,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77450 : Forces 13 101 10 [1,4,0,6,0,3,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step137649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137650⟩, True.intro⟩, step137651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137652⟩, True.intro⟩, step137653⟩, True.intro⟩
  decide +kernel

theorem step137654 : Forces 13 101 11 [1,4,0,6,0,3,0,8,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137655 : Forces 13 101 11 [1,4,10,6,0,3,0,8,9,7,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step137656 : Forces 13 101 11 [1,4,0,6,10,3,0,8,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step137657 : Forces 13 101 11 [1,4,0,6,0,3,10,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step137658 : Forces 13 101 11 [1,4,0,6,0,3,0,8,9,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step77451 : Forces 13 101 10 [1,4,0,6,0,3,0,8,9,7,0,2] [] Required := by
  refine splitGap ?_ step137654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137655⟩, True.intro⟩, step137656⟩, True.intro⟩, step137657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137658⟩, True.intro⟩
  decide +kernel

theorem step137659 : Forces 13 101 11 [1,4,0,6,0,3,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137660 : Forces 13 101 11 [1,4,10,6,0,3,0,8,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step137661 : Forces 13 101 11 [1,4,0,6,10,3,0,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step137662 : Forces 13 101 11 [1,4,0,6,0,3,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step137663 : Forces 13 101 11 [1,4,0,6,0,3,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step77452 : Forces 13 101 10 [1,4,0,6,0,3,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step137659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137660⟩, True.intro⟩, step137661⟩, True.intro⟩, step137662⟩, True.intro⟩, step137663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36659 : Forces 13 101 9 [1,4,0,6,0,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step77447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77448⟩, True.intro⟩, step77449⟩, True.intro⟩, step77450⟩, True.intro⟩, step77451⟩, True.intro⟩, step77452⟩, True.intro⟩
  decide +kernel

theorem step77453 : Forces 13 101 10 [1,4,0,6,0,3,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77454 : Forces 13 101 10 [1,4,9,6,0,3,0,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step77455 : Forces 13 101 10 [1,4,0,6,9,3,0,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step77456 : Forces 13 101 10 [1,4,0,6,0,3,9,0,8,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step137664 : Forces 13 101 11 [1,4,0,6,0,3,0,9,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137665 : Forces 13 101 11 [1,4,10,6,0,3,0,9,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137666 : Forces 13 101 11 [1,4,0,6,10,3,0,9,8,7,0,2] [] Required := by
  refine priced 9996 [(185,p 0x19316a18b48c5a0c98730a39449c834618830c2),(648,p 0x19316a18b48c5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step137667 : Forces 13 101 11 [1,4,0,6,0,3,10,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step137668 : Forces 13 101 11 [1,4,0,6,0,3,0,9,8,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step77457 : Forces 13 101 10 [1,4,0,6,0,3,0,9,8,7,0,2] [] Required := by
  refine splitGap ?_ step137664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137665⟩, True.intro⟩, step137666⟩, True.intro⟩, step137667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137668⟩, True.intro⟩
  decide +kernel

theorem step137669 : Forces 13 101 11 [1,4,0,6,0,3,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137670 : Forces 13 101 11 [1,4,10,6,0,3,0,0,8,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step137671 : Forces 13 101 11 [1,4,0,6,10,3,0,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step137672 : Forces 13 101 11 [1,4,0,6,0,3,10,0,8,7,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step137673 : Forces 13 101 11 [1,4,0,6,0,3,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step77458 : Forces 13 101 10 [1,4,0,6,0,3,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step137669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137670⟩, True.intro⟩, step137671⟩, True.intro⟩, step137672⟩, step137673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36660 : Forces 13 101 9 [1,4,0,6,0,3,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step77453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77454⟩, True.intro⟩, step77455⟩, True.intro⟩, step77456⟩, step77457⟩, True.intro⟩, True.intro⟩, step77458⟩, True.intro⟩
  decide +kernel

theorem step77459 : Forces 13 101 10 [1,4,0,6,0,3,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77460 : Forces 13 101 10 [1,4,9,6,0,3,0,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step77461 : Forces 13 101 10 [1,4,0,6,9,3,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step214421 : Forces 13 101 12 [1,4,0,6,0,3,9,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214422 : Forces 13 101 12 [1,4,11,6,0,3,9,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214423 : Forces 13 101 12 [1,4,0,6,11,3,9,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step379516 : Forces 13 101 14 [1,4,0,6,0,3,9,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379517 : Forces 13 101 14 [1,4,13,6,0,3,9,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419700 : Forces 13 101 15 [1,4,0,6,13,3,9,11,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419701 : Forces 13 101 15 [1,4,14,6,13,3,9,11,0,7,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step419702 : Forces 13 101 15 [1,4,0,6,13,3,9,11,14,7,8,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step379518 : Forces 13 101 14 [1,4,0,6,13,3,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step419700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379519 : Forces 13 101 14 [1,4,0,6,0,3,9,11,13,7,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step306978 : Forces 13 101 13 [1,4,0,6,0,3,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step379516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379517⟩, True.intro⟩, step379518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214424 : Forces 13 101 12 [1,4,0,6,0,3,9,11,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step306978
  decide +kernel

theorem step379520 : Forces 13 101 14 [1,4,0,6,0,3,9,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379521 : Forces 13 101 14 [1,4,13,6,0,3,9,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419703 : Forces 13 101 15 [1,4,0,6,13,3,9,0,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419704 : Forces 13 101 15 [1,4,14,6,13,3,9,0,11,7,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step419705 : Forces 13 101 15 [1,4,0,6,13,3,9,14,11,7,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step379522 : Forces 13 101 14 [1,4,0,6,13,3,9,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step419703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419706 : Forces 13 101 15 [1,4,0,6,0,3,9,13,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419707 : Forces 13 101 15 [1,4,14,6,0,3,9,13,11,7,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step419708 : Forces 13 101 15 [1,4,0,6,14,3,9,13,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379523 : Forces 13 101 14 [1,4,0,6,0,3,9,13,11,7,8,2] [] Required := by
  refine splitGap ?_ step419706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419707⟩, True.intro⟩, step419708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306979 : Forces 13 101 13 [1,4,0,6,0,3,9,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step379520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379521⟩, True.intro⟩, step379522⟩, True.intro⟩, True.intro⟩, step379523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214425 : Forces 13 101 12 [1,4,0,6,0,3,9,0,11,7,8,2] [] Required := by
  refine advance 5 7 ?_ step306979
  decide +kernel

theorem step137674 : Forces 13 101 11 [1,4,0,6,0,3,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step214421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214422⟩, True.intro⟩, step214423⟩, True.intro⟩, True.intro⟩, step214424⟩, step214425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77462 : Forces 13 101 10 [1,4,0,6,0,3,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137674
  decide +kernel

theorem step214426 : Forces 13 101 12 [1,4,0,6,0,3,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214427 : Forces 13 101 12 [1,4,11,6,0,3,0,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214428 : Forces 13 101 12 [1,4,0,6,11,3,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step306980 : Forces 13 101 13 [1,4,0,6,0,3,11,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step306981 : Forces 13 101 13 [1,4,12,6,0,3,11,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306982 : Forces 13 101 13 [1,4,0,6,12,3,11,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step379524 : Forces 13 101 14 [1,4,0,6,0,3,11,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step379525 : Forces 13 101 14 [1,4,13,6,0,3,11,9,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379526 : Forces 13 101 14 [1,4,0,6,13,3,11,9,12,7,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step306983 : Forces 13 101 13 [1,4,0,6,0,3,11,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step379524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379525⟩, True.intro⟩, step379526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214429 : Forces 13 101 12 [1,4,0,6,0,3,11,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step306980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306981⟩, True.intro⟩, step306982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306984 : Forces 13 101 13 [1,4,0,6,0,3,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306985 : Forces 13 101 13 [1,4,12,6,0,3,0,9,11,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306986 : Forces 13 101 13 [1,4,0,6,12,3,0,9,11,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step306987 : Forces 13 101 13 [1,4,0,6,0,3,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step214430 : Forces 13 101 12 [1,4,0,6,0,3,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step306984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306985⟩, True.intro⟩, step306986⟩, True.intro⟩, step306987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137675 : Forces 13 101 11 [1,4,0,6,0,3,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step214426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214427⟩, True.intro⟩, step214428⟩, True.intro⟩, step214429⟩, True.intro⟩, step214430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77463 : Forces 13 101 10 [1,4,0,6,0,3,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137675
  decide +kernel

theorem step214431 : Forces 13 101 12 [1,4,0,6,0,3,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214432 : Forces 13 101 12 [1,4,11,6,0,3,0,0,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214433 : Forces 13 101 12 [1,4,0,6,11,3,0,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step306988 : Forces 13 101 13 [1,4,0,6,0,3,11,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step306989 : Forces 13 101 13 [1,4,12,6,0,3,11,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306990 : Forces 13 101 13 [1,4,0,6,12,3,11,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step306991 : Forces 13 101 13 [1,4,0,6,0,3,11,12,9,7,8,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step214434 : Forces 13 101 12 [1,4,0,6,0,3,11,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step306988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306989⟩, True.intro⟩, step306990⟩, True.intro⟩, True.intro⟩, step306991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306992 : Forces 13 101 13 [1,4,0,6,0,3,0,11,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step306993 : Forces 13 101 13 [1,4,12,6,0,3,0,11,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306994 : Forces 13 101 13 [1,4,0,6,12,3,0,11,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step306995 : Forces 13 101 13 [1,4,0,6,0,3,12,11,9,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step214435 : Forces 13 101 12 [1,4,0,6,0,3,0,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step306992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306993⟩, True.intro⟩, step306994⟩, True.intro⟩, step306995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137676 : Forces 13 101 11 [1,4,0,6,0,3,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step214431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214432⟩, True.intro⟩, step214433⟩, True.intro⟩, step214434⟩, step214435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77464 : Forces 13 101 10 [1,4,0,6,0,3,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137676
  decide +kernel

theorem step36661 : Forces 13 101 9 [1,4,0,6,0,3,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step77459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77460⟩, True.intro⟩, step77461⟩, True.intro⟩, step77462⟩, step77463⟩, step77464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16426 : Forces 13 101 8 [1,4,0,6,0,3,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step36655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36656⟩, True.intro⟩, step36657⟩, True.intro⟩, step36658⟩, step36659⟩, step36660⟩, True.intro⟩, step36661⟩, True.intro⟩
  decide +kernel

end Pure13L101
