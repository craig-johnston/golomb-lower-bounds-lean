import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46396 : Forces 13 101 9 [3,1,0,0,0,5,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159538 : Forces 13 101 11 [3,1,8,0,0,5,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step159539 : Forces 13 101 11 [3,1,8,10,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step243566 : Forces 13 101 12 [3,1,8,0,10,5,0,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step243567 : Forces 13 101 12 [3,1,8,11,10,5,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step243568 : Forces 13 101 12 [3,1,8,0,10,5,11,7,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a326250292714930949478c41862083102),(893,p 0x3262d45494a058841842082102),(893,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step243569 : Forces 13 101 12 [3,1,8,0,10,5,0,7,11,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step243570 : Forces 13 101 12 [3,1,8,0,10,5,0,7,0,6,11,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step159540 : Forces 13 101 11 [3,1,8,0,10,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step243566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step243567⟩, True.intro⟩, True.intro⟩, step243568⟩, True.intro⟩, step243569⟩, True.intro⟩, step243570⟩, True.intro⟩
  decide +kernel

theorem step159541 : Forces 13 101 11 [3,1,8,0,0,5,10,7,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step159542 : Forces 13 101 11 [3,1,8,0,0,5,0,7,10,6,0,2] [] Required := by
  refine priced 10000 [(208,p 0x3262d4316918b41528e62678c41862083102),(417,p 0x3262d4316918b41524e62268c41862082902),(208,p 0x64c5a888e730d24420c2104),(1042,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step159543 : Forces 13 101 11 [3,1,8,0,0,5,0,7,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step95181 : Forces 13 101 10 [3,1,8,0,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step159538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159539⟩, step159540⟩, True.intro⟩, step159541⟩, True.intro⟩, step159542⟩, True.intro⟩, step159543⟩, True.intro⟩
  decide +kernel

theorem step46397 : Forces 13 101 9 [3,1,8,0,0,5,0,7,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step95181
  decide +kernel

theorem step95182 : Forces 13 101 10 [3,1,0,8,0,5,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95183 : Forces 13 101 10 [3,1,9,8,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95184 : Forces 13 101 10 [3,1,0,8,9,5,0,7,0,6,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159544 : Forces 13 101 11 [3,1,0,8,0,5,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159545 : Forces 13 101 11 [3,1,10,8,0,5,9,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step159546 : Forces 13 101 11 [3,1,0,8,10,5,9,7,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159547 : Forces 13 101 11 [3,1,0,8,0,5,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step159548 : Forces 13 101 11 [3,1,0,8,0,5,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step95185 : Forces 13 101 10 [3,1,0,8,0,5,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step159544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159545⟩, True.intro⟩, step159546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159547⟩, True.intro⟩, step159548⟩, True.intro⟩
  decide +kernel

theorem step95186 : Forces 13 101 10 [3,1,0,8,0,5,0,7,9,6,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159549 : Forces 13 101 11 [3,1,0,8,0,5,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159550 : Forces 13 101 11 [3,1,10,8,0,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159551 : Forces 13 101 11 [3,1,0,8,10,5,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159552 : Forces 13 101 11 [3,1,0,8,0,5,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step159553 : Forces 13 101 11 [3,1,0,8,0,5,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95187 : Forces 13 101 10 [3,1,0,8,0,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step159549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159550⟩, True.intro⟩, step159551⟩, True.intro⟩, step159552⟩, True.intro⟩, step159553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46398 : Forces 13 101 9 [3,1,0,8,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step95182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95183⟩, True.intro⟩, step95184⟩, True.intro⟩, step95185⟩, True.intro⟩, step95186⟩, True.intro⟩, step95187⟩, True.intro⟩
  decide +kernel

theorem step95188 : Forces 13 101 10 [3,1,0,0,8,5,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95189 : Forces 13 101 10 [3,1,9,0,8,5,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95190 : Forces 13 101 10 [3,1,0,9,8,5,0,7,0,6,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step95191 : Forces 13 101 10 [3,1,0,0,8,5,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95192 : Forces 13 101 10 [3,1,0,0,8,5,0,7,9,6,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step159554 : Forces 13 101 11 [3,1,0,0,8,5,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159555 : Forces 13 101 11 [3,1,10,0,8,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step339430 : Forces 13 101 13 [3,1,0,10,8,5,0,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339431 : Forces 13 101 13 [3,1,12,10,8,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step339432 : Forces 13 101 13 [3,1,0,10,8,5,12,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step339433 : Forces 13 101 13 [3,1,0,10,8,5,0,7,12,6,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step243571 : Forces 13 101 12 [3,1,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step339430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339432⟩, True.intro⟩, step339433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159556 : Forces 13 101 11 [3,1,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step243571
  decide +kernel

theorem step159557 : Forces 13 101 11 [3,1,0,0,8,5,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step159558 : Forces 13 101 11 [3,1,0,0,8,5,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95193 : Forces 13 101 10 [3,1,0,0,8,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step159554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159555⟩, step159556⟩, True.intro⟩, True.intro⟩, step159557⟩, True.intro⟩, step159558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46399 : Forces 13 101 9 [3,1,0,0,8,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step95188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95189⟩, step95190⟩, True.intro⟩, True.intro⟩, step95191⟩, True.intro⟩, step95192⟩, True.intro⟩, step95193⟩, True.intro⟩
  decide +kernel

theorem step95194 : Forces 13 101 10 [3,1,0,0,0,5,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95195 : Forces 13 101 10 [3,1,9,0,0,5,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step159559 : Forces 13 101 11 [3,1,0,9,0,5,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159560 : Forces 13 101 11 [3,1,10,9,0,5,8,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step159561 : Forces 13 101 11 [3,1,0,9,10,5,8,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159562 : Forces 13 101 11 [3,1,0,9,0,5,8,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step243572 : Forces 13 101 12 [3,1,0,9,0,5,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step243573 : Forces 13 101 12 [3,1,11,9,0,5,8,7,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step243574 : Forces 13 101 12 [3,1,0,9,11,5,8,7,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243575 : Forces 13 101 12 [3,1,0,9,0,5,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159563 : Forces 13 101 11 [3,1,0,9,0,5,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step243572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243573⟩, True.intro⟩, step243574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95196 : Forces 13 101 10 [3,1,0,9,0,5,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step159559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159560⟩, True.intro⟩, step159561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159562⟩, True.intro⟩, step159563⟩, True.intro⟩
  decide +kernel

theorem step95197 : Forces 13 101 10 [3,1,0,0,9,5,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95198 : Forces 13 101 10 [3,1,0,0,0,5,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step95199 : Forces 13 101 10 [3,1,0,0,0,5,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step46400 : Forces 13 101 9 [3,1,0,0,0,5,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step95194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95195⟩, step95196⟩, step95197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95198⟩, True.intro⟩, step95199⟩, True.intro⟩
  decide +kernel

theorem step46401 : Forces 13 101 9 [3,1,0,0,0,5,0,7,8,6,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95200 : Forces 13 101 10 [3,1,0,0,0,5,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95201 : Forces 13 101 10 [3,1,9,0,0,5,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243576 : Forces 13 101 12 [3,1,0,9,0,5,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243577 : Forces 13 101 12 [3,1,11,9,0,5,0,7,0,6,8,2] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step243578 : Forces 13 101 12 [3,1,0,9,11,5,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step243579 : Forces 13 101 12 [3,1,0,9,0,5,11,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step243580 : Forces 13 101 12 [3,1,0,9,0,5,0,7,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159564 : Forces 13 101 11 [3,1,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step243576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243577⟩, True.intro⟩, step243578⟩, True.intro⟩, step243579⟩, True.intro⟩, step243580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95202 : Forces 13 101 10 [3,1,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step159564
  decide +kernel

theorem step95203 : Forces 13 101 10 [3,1,0,0,9,5,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step95204 : Forces 13 101 10 [3,1,0,0,0,5,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step95205 : Forces 13 101 10 [3,1,0,0,0,5,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step46402 : Forces 13 101 9 [3,1,0,0,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step95200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95201⟩, step95202⟩, step95203⟩, True.intro⟩, step95204⟩, True.intro⟩, step95205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20336 : Forces 13 101 8 [3,1,0,0,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step46396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46397⟩, step46398⟩, step46399⟩, True.intro⟩, step46400⟩, True.intro⟩, step46401⟩, True.intro⟩, step46402⟩, True.intro⟩
  decide +kernel

theorem step46403 : Forces 13 101 9 [3,1,0,0,0,5,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46404 : Forces 13 101 9 [3,1,8,0,0,5,0,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d255320e61e68841842082102)] ?_
  decide +kernel

theorem step46405 : Forces 13 101 9 [3,1,0,8,0,5,0,0,7,6,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step46406 : Forces 13 101 9 [3,1,0,0,8,5,0,0,7,6,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step46407 : Forces 13 101 9 [3,1,0,0,0,5,8,0,7,6,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step46408 : Forces 13 101 9 [3,1,0,0,0,5,0,8,7,6,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step46409 : Forces 13 101 9 [3,1,0,0,0,5,0,0,7,6,8,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20337 : Forces 13 101 8 [3,1,0,0,0,5,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step46403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46404⟩, step46405⟩, step46406⟩, True.intro⟩, step46407⟩, step46408⟩, True.intro⟩, True.intro⟩, step46409⟩, True.intro⟩
  decide +kernel

theorem step46410 : Forces 13 101 9 [3,1,0,0,0,5,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46411 : Forces 13 101 9 [3,1,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159565 : Forces 13 101 11 [3,1,0,8,0,5,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159566 : Forces 13 101 11 [3,1,10,8,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step159567 : Forces 13 101 11 [3,1,0,8,10,5,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step159568 : Forces 13 101 11 [3,1,0,8,0,5,10,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step243581 : Forces 13 101 12 [3,1,0,8,0,5,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243582 : Forces 13 101 12 [3,1,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step339434 : Forces 13 101 13 [3,1,0,8,11,5,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339435 : Forces 13 101 13 [3,1,12,8,11,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430130 : Forces 13 101 15 [3,1,0,8,11,5,12,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430131 : Forces 13 101 15 [3,1,14,8,11,5,12,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430132 : Forces 13 101 15 [3,1,0,8,11,5,12,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step398664 : Forces 13 101 14 [3,1,0,8,11,5,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step430130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339436 : Forces 13 101 13 [3,1,0,8,11,5,12,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398664
  decide +kernel

theorem step430133 : Forces 13 101 15 [3,1,0,8,11,5,0,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step430134 : Forces 13 101 15 [3,1,14,8,11,5,0,10,12,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430135 : Forces 13 101 15 [3,1,0,8,11,5,14,10,12,6,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step398665 : Forces 13 101 14 [3,1,0,8,11,5,0,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step430133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339437 : Forces 13 101 13 [3,1,0,8,11,5,0,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398665
  decide +kernel

theorem step243583 : Forces 13 101 12 [3,1,0,8,11,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step339434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339436⟩, True.intro⟩, step339437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339438 : Forces 13 101 13 [3,1,0,8,0,5,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339439 : Forces 13 101 13 [3,1,12,8,0,5,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430136 : Forces 13 101 15 [3,1,0,8,12,5,11,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430137 : Forces 13 101 15 [3,1,14,8,12,5,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430138 : Forces 13 101 15 [3,1,0,8,12,5,11,10,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step398666 : Forces 13 101 14 [3,1,0,8,12,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step430136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339440 : Forces 13 101 13 [3,1,0,8,12,5,11,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398666
  decide +kernel

theorem step339441 : Forces 13 101 13 [3,1,0,8,0,5,11,10,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step243584 : Forces 13 101 12 [3,1,0,8,0,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step339438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339439⟩, True.intro⟩, step339440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243585 : Forces 13 101 12 [3,1,0,8,0,5,0,10,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159569 : Forces 13 101 11 [3,1,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step243581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243582⟩, True.intro⟩, step243583⟩, True.intro⟩, step243584⟩, True.intro⟩, step243585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159570 : Forces 13 101 11 [3,1,0,8,0,5,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(833,p 0x113c7398314a)] ?_
  decide +kernel

theorem step95206 : Forces 13 101 10 [3,1,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step159565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159566⟩, True.intro⟩, step159567⟩, True.intro⟩, step159568⟩, step159569⟩, step159570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46412 : Forces 13 101 9 [3,1,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step95206
  decide +kernel

theorem step46413 : Forces 13 101 9 [3,1,0,0,8,5,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step46414 : Forces 13 101 9 [3,1,0,0,0,5,8,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step159571 : Forces 13 101 11 [3,1,0,0,0,5,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159572 : Forces 13 101 11 [3,1,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step243586 : Forces 13 101 12 [3,1,0,10,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243587 : Forces 13 101 12 [3,1,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step339442 : Forces 13 101 13 [3,1,0,10,11,5,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339443 : Forces 13 101 13 [3,1,12,10,11,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430139 : Forces 13 101 15 [3,1,0,10,11,5,12,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430140 : Forces 13 101 15 [3,1,14,10,11,5,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430141 : Forces 13 101 15 [3,1,0,10,11,5,12,8,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step398667 : Forces 13 101 14 [3,1,0,10,11,5,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step430139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339444 : Forces 13 101 13 [3,1,0,10,11,5,12,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398667
  decide +kernel

theorem step339445 : Forces 13 101 13 [3,1,0,10,11,5,0,8,12,6,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step243588 : Forces 13 101 12 [3,1,0,10,11,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step339442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339444⟩, True.intro⟩, step339445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339446 : Forces 13 101 13 [3,1,0,10,0,5,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339447 : Forces 13 101 13 [3,1,12,10,0,5,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430142 : Forces 13 101 15 [3,1,0,10,12,5,11,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430143 : Forces 13 101 15 [3,1,14,10,12,5,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430144 : Forces 13 101 15 [3,1,0,10,12,5,11,8,14,6,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step398668 : Forces 13 101 14 [3,1,0,10,12,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step430142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339448 : Forces 13 101 13 [3,1,0,10,12,5,11,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398668
  decide +kernel

theorem step339449 : Forces 13 101 13 [3,1,0,10,0,5,11,8,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step243589 : Forces 13 101 12 [3,1,0,10,0,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step339446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339447⟩, True.intro⟩, step339448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243590 : Forces 13 101 12 [3,1,0,10,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159573 : Forces 13 101 11 [3,1,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step243586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243587⟩, True.intro⟩, step243588⟩, True.intro⟩, step243589⟩, True.intro⟩, step243590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159574 : Forces 13 101 11 [3,1,0,0,10,5,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step159575 : Forces 13 101 11 [3,1,0,0,0,5,10,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step159576 : Forces 13 101 11 [3,1,0,0,0,5,0,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95207 : Forces 13 101 10 [3,1,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step159571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159572⟩, step159573⟩, step159574⟩, True.intro⟩, step159575⟩, True.intro⟩, step159576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46415 : Forces 13 101 9 [3,1,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step95207
  decide +kernel

theorem step46416 : Forces 13 101 9 [3,1,0,0,0,5,0,0,8,6,7,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20338 : Forces 13 101 8 [3,1,0,0,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step46410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46411⟩, step46412⟩, step46413⟩, True.intro⟩, step46414⟩, step46415⟩, step46416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20339 : Forces 13 101 8 [3,1,0,0,0,5,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20340 : Forces 13 101 8 [3,1,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
