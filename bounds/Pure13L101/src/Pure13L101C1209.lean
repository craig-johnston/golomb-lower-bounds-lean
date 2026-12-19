import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36844 : Forces 13 101 9 [1,4,0,0,0,3,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77793 : Forces 13 101 10 [1,4,8,0,0,3,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77794 : Forces 13 101 10 [1,4,8,9,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77795 : Forces 13 101 10 [1,4,8,0,9,3,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step77796 : Forces 13 101 10 [1,4,8,0,0,3,9,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step77797 : Forces 13 101 10 [1,4,8,0,0,3,0,7,9,6,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77798 : Forces 13 101 10 [1,4,8,0,0,3,0,7,0,6,9,2] [] Required := by
  refine priced 9 [(1,p 0xa94941120e61a58841842082102),(1,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step36845 : Forces 13 101 9 [1,4,8,0,0,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step77793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77794⟩, step77795⟩, True.intro⟩, step77796⟩, True.intro⟩, step77797⟩, True.intro⟩, step77798⟩, True.intro⟩
  decide +kernel

theorem step77799 : Forces 13 101 10 [1,4,0,8,0,3,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77800 : Forces 13 101 10 [1,4,9,8,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77801 : Forces 13 101 10 [1,4,0,8,9,3,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138013 : Forces 13 101 11 [1,4,0,8,0,3,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138014 : Forces 13 101 11 [1,4,10,8,0,3,9,7,0,6,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51525281e3148),(833,p 0x3262d45494a0314a)] ?_
  decide +kernel

theorem step138015 : Forces 13 101 11 [1,4,0,8,10,3,9,7,0,6,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step138016 : Forces 13 101 11 [1,4,0,8,0,3,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step138017 : Forces 13 101 11 [1,4,0,8,0,3,9,7,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77802 : Forces 13 101 10 [1,4,0,8,0,3,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step138013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138014⟩, True.intro⟩, step138015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138016⟩, True.intro⟩, step138017⟩, True.intro⟩
  decide +kernel

theorem step77803 : Forces 13 101 10 [1,4,0,8,0,3,0,7,9,6,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138018 : Forces 13 101 11 [1,4,0,8,0,3,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138019 : Forces 13 101 11 [1,4,10,8,0,3,0,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step307572 : Forces 13 101 13 [1,4,0,8,10,3,0,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307573 : Forces 13 101 13 [1,4,12,8,10,3,0,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307574 : Forces 13 101 13 [1,4,0,8,10,3,12,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step307575 : Forces 13 101 13 [1,4,0,8,10,3,0,7,12,6,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step214923 : Forces 13 101 12 [1,4,0,8,10,3,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step307572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307574⟩, True.intro⟩, step307575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138020 : Forces 13 101 11 [1,4,0,8,10,3,0,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step214923
  decide +kernel

theorem step138021 : Forces 13 101 11 [1,4,0,8,0,3,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step138022 : Forces 13 101 11 [1,4,0,8,0,3,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step77804 : Forces 13 101 10 [1,4,0,8,0,3,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step138018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138019⟩, True.intro⟩, step138020⟩, True.intro⟩, step138021⟩, True.intro⟩, step138022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36846 : Forces 13 101 9 [1,4,0,8,0,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step77799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77800⟩, True.intro⟩, step77801⟩, True.intro⟩, step77802⟩, True.intro⟩, step77803⟩, True.intro⟩, step77804⟩, True.intro⟩
  decide +kernel

theorem step77805 : Forces 13 101 10 [1,4,0,0,8,3,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step138023 : Forces 13 101 11 [1,4,9,0,8,3,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138024 : Forces 13 101 11 [1,4,9,10,8,3,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138025 : Forces 13 101 11 [1,4,9,0,8,3,10,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step138026 : Forces 13 101 11 [1,4,9,0,8,3,0,7,10,6,0,2] [] Required := by
  refine priced 80 [(6,p 0x19316a18b48c5a0a94730939468c41862083102),(7,p 0x3262d43c73982108),(1,p 0x64c5a82108)] ?_
  decide +kernel

theorem step138027 : Forces 13 101 11 [1,4,9,0,8,3,0,7,0,6,10,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step77806 : Forces 13 101 10 [1,4,9,0,8,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step138023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138024⟩, True.intro⟩, True.intro⟩, step138025⟩, True.intro⟩, step138026⟩, True.intro⟩, step138027⟩, True.intro⟩
  decide +kernel

theorem step77807 : Forces 13 101 10 [1,4,0,9,8,3,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step77808 : Forces 13 101 10 [1,4,0,0,8,3,9,7,0,6,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step138028 : Forces 13 101 11 [1,4,0,0,8,3,0,7,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step138029 : Forces 13 101 11 [1,4,10,0,8,3,0,7,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step138030 : Forces 13 101 11 [1,4,0,10,8,3,0,7,9,6,0,2] [] Required := by
  refine priced 9996 [(185,p 0x19316a18b48c5a0c98730a39449c834618830c2),(648,p 0x19316a18b48c5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step138031 : Forces 13 101 11 [1,4,0,0,8,3,10,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step138032 : Forces 13 101 11 [1,4,0,0,8,3,0,7,9,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step77809 : Forces 13 101 10 [1,4,0,0,8,3,0,7,9,6,0,2] [] Required := by
  refine splitGap ?_ step138028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138029⟩, step138030⟩, True.intro⟩, True.intro⟩, step138031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138032⟩, True.intro⟩
  decide +kernel

theorem step77810 : Forces 13 101 10 [1,4,0,0,8,3,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36847 : Forces 13 101 9 [1,4,0,0,8,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step77805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77806⟩, step77807⟩, True.intro⟩, True.intro⟩, step77808⟩, True.intro⟩, step77809⟩, True.intro⟩, step77810⟩, True.intro⟩
  decide +kernel

theorem step77811 : Forces 13 101 10 [1,4,0,0,0,3,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step77812 : Forces 13 101 10 [1,4,9,0,0,3,8,7,0,6,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step138033 : Forces 13 101 11 [1,4,0,9,0,3,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138034 : Forces 13 101 11 [1,4,10,9,0,3,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step138035 : Forces 13 101 11 [1,4,0,9,10,3,8,7,0,6,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step138036 : Forces 13 101 11 [1,4,0,9,0,3,8,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138037 : Forces 13 101 11 [1,4,0,9,0,3,8,7,0,6,10,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step77813 : Forces 13 101 10 [1,4,0,9,0,3,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step138033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138034⟩, True.intro⟩, step138035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138036⟩, True.intro⟩, step138037⟩, True.intro⟩
  decide +kernel

theorem step77814 : Forces 13 101 10 [1,4,0,0,9,3,8,7,0,6,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step77815 : Forces 13 101 10 [1,4,0,0,0,3,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step77816 : Forces 13 101 10 [1,4,0,0,0,3,8,7,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36848 : Forces 13 101 9 [1,4,0,0,0,3,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step77811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77812⟩, step77813⟩, step77814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77815⟩, True.intro⟩, step77816⟩, True.intro⟩
  decide +kernel

theorem step36849 : Forces 13 101 9 [1,4,0,0,0,3,0,7,8,6,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step77817 : Forces 13 101 10 [1,4,0,0,0,3,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77818 : Forces 13 101 10 [1,4,9,0,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step214924 : Forces 13 101 12 [1,4,0,9,0,3,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214925 : Forces 13 101 12 [1,4,11,9,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step214926 : Forces 13 101 12 [1,4,0,9,11,3,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step214927 : Forces 13 101 12 [1,4,0,9,0,3,11,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step214928 : Forces 13 101 12 [1,4,0,9,0,3,0,7,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step138038 : Forces 13 101 11 [1,4,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step214924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214925⟩, True.intro⟩, step214926⟩, True.intro⟩, step214927⟩, True.intro⟩, step214928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77819 : Forces 13 101 10 [1,4,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step138038
  decide +kernel

theorem step214929 : Forces 13 101 12 [1,4,0,0,9,3,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214930 : Forces 13 101 12 [1,4,11,0,9,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step379976 : Forces 13 101 14 [1,4,0,11,9,3,0,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step439226 : Forces 13 101 16 [1,4,13,11,9,3,0,7,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439227 : Forces 13 101 16 [1,4,13,11,9,3,15,7,0,6,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step439228 : Forces 13 101 16 [1,4,13,11,9,3,0,7,15,6,8,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step419911 : Forces 13 101 15 [1,4,13,11,9,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step439226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439227⟩, True.intro⟩, step439228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379977 : Forces 13 101 14 [1,4,13,11,9,3,0,7,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step419911
  decide +kernel

theorem step379978 : Forces 13 101 14 [1,4,0,11,9,3,13,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step379979 : Forces 13 101 14 [1,4,0,11,9,3,0,7,13,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step307576 : Forces 13 101 13 [1,4,0,11,9,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step379976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379978⟩, True.intro⟩, step379979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214931 : Forces 13 101 12 [1,4,0,11,9,3,0,7,0,6,8,2] [] Required := by
  refine advance 4 6 ?_ step307576
  decide +kernel

theorem step214932 : Forces 13 101 12 [1,4,0,0,9,3,11,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step379980 : Forces 13 101 14 [1,4,0,0,9,3,0,7,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379981 : Forces 13 101 14 [1,4,13,0,9,3,0,7,11,6,8,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step379982 : Forces 13 101 14 [1,4,0,13,9,3,0,7,11,6,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step379983 : Forces 13 101 14 [1,4,0,0,9,3,13,7,11,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step307577 : Forces 13 101 13 [1,4,0,0,9,3,0,7,11,6,8,2] [] Required := by
  refine splitGap ?_ step379980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379981⟩, step379982⟩, True.intro⟩, True.intro⟩, step379983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214933 : Forces 13 101 12 [1,4,0,0,9,3,0,7,11,6,8,2] [] Required := by
  refine advance 4 6 ?_ step307577
  decide +kernel

theorem step138039 : Forces 13 101 11 [1,4,0,0,9,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step214929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214930⟩, step214931⟩, True.intro⟩, True.intro⟩, step214932⟩, True.intro⟩, step214933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77820 : Forces 13 101 10 [1,4,0,0,9,3,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step138039
  decide +kernel

theorem step77821 : Forces 13 101 10 [1,4,0,0,0,3,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step77822 : Forces 13 101 10 [1,4,0,0,0,3,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step36850 : Forces 13 101 9 [1,4,0,0,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step77817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77818⟩, step77819⟩, step77820⟩, True.intro⟩, step77821⟩, True.intro⟩, step77822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16465 : Forces 13 101 8 [1,4,0,0,0,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step36844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36845⟩, step36846⟩, step36847⟩, True.intro⟩, step36848⟩, True.intro⟩, step36849⟩, True.intro⟩, step36850⟩, True.intro⟩
  decide +kernel

theorem step36851 : Forces 13 101 9 [1,4,0,0,0,3,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step36852 : Forces 13 101 9 [1,4,8,0,0,3,0,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step77823 : Forces 13 101 10 [1,4,0,8,0,3,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77824 : Forces 13 101 10 [1,4,9,8,0,3,0,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step138040 : Forces 13 101 11 [1,4,0,8,9,3,0,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step138041 : Forces 13 101 11 [1,4,10,8,9,3,0,0,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step138042 : Forces 13 101 11 [1,4,0,8,9,3,10,0,7,6,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step138043 : Forces 13 101 11 [1,4,0,8,9,3,0,10,7,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step138044 : Forces 13 101 11 [1,4,0,8,9,3,0,0,7,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77825 : Forces 13 101 10 [1,4,0,8,9,3,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step138040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138042⟩, step138043⟩, True.intro⟩, True.intro⟩, step138044⟩, True.intro⟩
  decide +kernel

theorem step77826 : Forces 13 101 10 [1,4,0,8,0,3,9,0,7,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step77827 : Forces 13 101 10 [1,4,0,8,0,3,0,9,7,6,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step77828 : Forces 13 101 10 [1,4,0,8,0,3,0,0,7,6,9,2] [] Required := by
  refine priced 20 [(1,p 0x55320e61e314824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2),(1,p 0x5511ce61e314824318818c2)] ?_
  decide +kernel

theorem step36853 : Forces 13 101 9 [1,4,0,8,0,3,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step77823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77824⟩, True.intro⟩, step77825⟩, True.intro⟩, step77826⟩, step77827⟩, True.intro⟩, True.intro⟩, step77828⟩, True.intro⟩
  decide +kernel

theorem step77829 : Forces 13 101 10 [1,4,0,0,8,3,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step77830 : Forces 13 101 10 [1,4,9,0,8,3,0,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step77831 : Forces 13 101 10 [1,4,0,9,8,3,0,0,7,6,0,2] [] Required := by
  refine priced 10002 [(294,p 0x3262d4316932a94730939441c834618830c2),(294,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b4953c739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step138045 : Forces 13 101 11 [1,4,0,0,8,3,9,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step138046 : Forces 13 101 11 [1,4,10,0,8,3,9,0,7,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b499290714830a41478e41862083102),(3,p 0xc98b5094202908)] ?_
  decide +kernel

theorem step138047 : Forces 13 101 11 [1,4,0,10,8,3,9,0,7,6,0,2] [] Required := by
  refine priced 10000 [(526,p 0x19316a18b499290714830941442083c618830c2),(527,p 0x64c5a862d24c941c420c24418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step138048 : Forces 13 101 11 [1,4,0,0,8,3,9,10,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step138049 : Forces 13 101 11 [1,4,0,0,8,3,9,0,7,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77832 : Forces 13 101 10 [1,4,0,0,8,3,9,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step138045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138046⟩, step138047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138048⟩, True.intro⟩, True.intro⟩, step138049⟩, True.intro⟩
  decide +kernel

theorem step77833 : Forces 13 101 10 [1,4,0,0,8,3,0,9,7,6,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step77834 : Forces 13 101 10 [1,4,0,0,8,3,0,0,7,6,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36854 : Forces 13 101 9 [1,4,0,0,8,3,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step77829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77830⟩, step77831⟩, True.intro⟩, True.intro⟩, step77832⟩, step77833⟩, True.intro⟩, True.intro⟩, step77834⟩, True.intro⟩
  decide +kernel

theorem step77835 : Forces 13 101 10 [1,4,0,0,0,3,8,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step77836 : Forces 13 101 10 [1,4,9,0,0,3,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step77837 : Forces 13 101 10 [1,4,0,9,0,3,8,0,7,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step138050 : Forces 13 101 11 [1,4,0,0,9,3,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step138051 : Forces 13 101 11 [1,4,10,0,9,3,8,0,7,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b495290712830941478c41852082902),(1,p 0x3262d44c841c2908),(3,p 0x18b5884202108)] ?_
  decide +kernel

theorem step138052 : Forces 13 101 11 [1,4,0,10,9,3,8,0,7,6,0,2] [] Required := by
  refine priced 10000 [(526,p 0x19316a18b499290714830941442083c618830c2),(527,p 0x64c5a862d24c941c420c24418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step138053 : Forces 13 101 11 [1,4,0,0,9,3,8,10,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step138054 : Forces 13 101 11 [1,4,0,0,9,3,8,0,7,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77838 : Forces 13 101 10 [1,4,0,0,9,3,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step138050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138051⟩, step138052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138053⟩, True.intro⟩, True.intro⟩, step138054⟩, True.intro⟩
  decide +kernel

theorem step77839 : Forces 13 101 10 [1,4,0,0,0,3,8,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step77840 : Forces 13 101 10 [1,4,0,0,0,3,8,0,7,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36855 : Forces 13 101 9 [1,4,0,0,0,3,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step77835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77836⟩, step77837⟩, step77838⟩, True.intro⟩, True.intro⟩, step77839⟩, True.intro⟩, True.intro⟩, step77840⟩, True.intro⟩
  decide +kernel

theorem step36856 : Forces 13 101 9 [1,4,0,0,0,3,0,8,7,6,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step36857 : Forces 13 101 9 [1,4,0,0,0,3,0,0,7,6,8,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16466 : Forces 13 101 8 [1,4,0,0,0,3,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step36851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36852⟩, step36853⟩, step36854⟩, True.intro⟩, step36855⟩, step36856⟩, True.intro⟩, True.intro⟩, step36857⟩, True.intro⟩
  decide +kernel

end Pure13L101
