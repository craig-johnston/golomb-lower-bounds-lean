import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5546 : Forces 15 137 11 [1,3,9,0,0,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step5547 : Forces 15 137 11 [1,3,9,10,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abaea9294111ce61a2948)] ?_
  decide +kernel

theorem step5548 : Forces 15 137 11 [1,3,9,0,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(196,p 0x1d75d5cb4a0a92730939478c41862083102),(588,p 0x1d75d5cb4a0a92730839468c41862083102),(392,p 0x3abaa992940839c2108),(197,p 0x195d54c94a039ce),(1568,p 0x6575494a439ce)] ?_
  decide +kernel

theorem step5549 : Forces 15 137 11 [1,3,9,0,0,8,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195d52529162108)] ?_
  decide +kernel

theorem step5550 : Forces 15 137 11 [1,3,9,0,0,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52941ce7162108)] ?_
  decide +kernel

theorem step12640 : Forces 15 137 12 [1,3,9,0,0,8,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step12641 : Forces 15 137 12 [1,3,9,11,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step12642 : Forces 15 137 12 [1,3,9,0,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 25 [(2,p 0xeba72d45cb4a0a92730839468c41862083102),(1,p 0x1d2d6b2a4a504473982108),(4,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step12643 : Forces 15 137 12 [1,3,9,0,0,8,11,6,0,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step12644 : Forces 15 137 12 [1,3,9,0,0,8,0,6,11,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad61ce7162108)] ?_
  decide +kernel

theorem step12645 : Forces 15 137 12 [1,3,9,0,0,8,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step12646 : Forces 15 137 12 [1,3,9,0,0,8,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step5551 : Forces 15 137 11 [1,3,9,0,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12641⟩, step12642⟩, True.intro⟩, step12643⟩, True.intro⟩, step12644⟩, True.intro⟩, step12645⟩, step12646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12647 : Forces 15 137 12 [1,3,9,0,0,8,0,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step12648 : Forces 15 137 12 [1,3,9,11,0,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(370,p 0xe9cc59d5cb4a0992731118a40c51862883142),(1111,p 0x1d398b2eb94941320e61e3148),(1112,p 0x5294)] ?_
  decide +kernel

theorem step12649 : Forces 15 137 12 [1,3,9,0,11,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc59b5cb4a0992730839468c41852082902),(2,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step12650 : Forces 15 137 12 [1,3,9,0,0,8,11,6,0,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6152529162108)] ?_
  decide +kernel

theorem step12651 : Forces 15 137 12 [1,3,9,0,0,8,0,6,11,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step12652 : Forces 15 137 12 [1,3,9,0,0,8,0,6,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step12653 : Forces 15 137 12 [1,3,9,0,0,8,0,6,0,0,10,11,5,2] [] Required := by
  refine priced 10000 [(1579,p 0x32a92941120e61e58841842082102),(526,p 0x2ea9294111ce61a2108),(527,p 0xaaa4a501ce71a2108),(1052,p 0x5532528162108)] ?_
  decide +kernel

theorem step5552 : Forces 15 137 11 [1,3,9,0,0,8,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12648⟩, step12649⟩, True.intro⟩, step12650⟩, True.intro⟩, step12651⟩, step12652⟩, True.intro⟩, step12653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5553 : Forces 15 137 11 [1,3,9,0,0,8,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

theorem step2455 : Forces 15 137 10 [1,3,9,0,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5547⟩, step5548⟩, True.intro⟩, step5549⟩, True.intro⟩, step5550⟩, step5551⟩, step5552⟩, step5553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5554 : Forces 15 137 11 [1,3,0,9,0,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e622394834518828c2),(2,p 0x3aeaeb94941320e61e314824418820c2),(2,p 0xeaeaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step5555 : Forces 15 137 11 [1,3,10,9,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abaea9294111ce61a2948)] ?_
  decide +kernel

theorem step5556 : Forces 15 137 11 [1,3,0,9,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d75d64b4a0a92730939441c834618830c2),(454,p 0x1d75d64b4a0a92730839439c834518828c2),(455,p 0xc6304a52)] ?_
  decide +kernel

theorem step5557 : Forces 15 137 11 [1,3,0,9,0,8,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1d75d5cb4a0524e29262241482c518828c2),(476,p 0xebabae525025271e314824418820c2),(477,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step5558 : Forces 15 137 11 [1,3,0,9,0,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x1d75d394918a41728e626414834618830c2),(159,p 0x1d75d394918a41528e626414834618830c2),(79,p 0x1d75d314916a41528e626414834618830c2),(595,p 0x1d757294914a41320e61a314824418820c2),(119,p 0x1d657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12654 : Forces 15 137 12 [1,3,0,9,0,8,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12655 : Forces 15 137 12 [1,3,11,9,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step12656 : Forces 15 137 12 [1,3,0,9,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0a94730939441c834618830c2),(465,p 0xeba72d464b4a0a92730839439c834518828c2),(232,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12657 : Forces 15 137 12 [1,3,0,9,0,8,11,6,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(444,p 0xeba72d45cb4a0524e29262241482c518828c2),(223,p 0xeba72d45cb4a0524e29262239482c518828c2),(444,p 0x75d316a2a525025271e314824418820c2),(222,p 0x7592d6a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step22914 : Forces 15 137 13 [1,3,0,9,0,8,0,6,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step22915 : Forces 15 137 13 [1,3,12,9,0,8,0,6,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step22916 : Forces 15 137 13 [1,3,0,9,12,8,0,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step22917 : Forces 15 137 13 [1,3,0,9,0,8,12,6,11,10,0,0,5,2] [] Required := by
  refine priced 10002 [(690,p 0x1d74e5a862d22d6822394834518828c2),(344,p 0xeba5ad42d691e314824418820c2),(173,p 0x7572d6a1a314824418820c2)] ?_
  decide +kernel

theorem step22918 : Forces 15 137 13 [1,3,0,9,0,8,0,6,11,10,12,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e62c731439891cc4172ce626414834618830c2),(416,p 0x1d398b1cc51524e622314834518828c2),(417,p 0xe9ac59320e61a314824418820c2)] ?_
  decide +kernel

theorem step22919 : Forces 15 137 13 [1,3,0,9,0,8,0,6,11,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step12658 : Forces 15 137 12 [1,3,0,9,0,8,0,6,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22915⟩, True.intro⟩, step22916⟩, True.intro⟩, step22917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22918⟩, step22919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12659 : Forces 15 137 12 [1,3,0,9,0,8,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0xe9cc58e628b96941524e62239482c518828c2),(1,p 0x74e62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step22920 : Forces 15 137 13 [1,3,0,9,0,8,0,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step22921 : Forces 15 137 13 [1,3,12,9,0,8,0,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22922 : Forces 15 137 13 [1,3,0,9,12,8,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22923 : Forces 15 137 13 [1,3,0,9,0,8,12,6,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22924 : Forces 15 137 13 [1,3,0,9,0,8,0,6,12,10,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step22925 : Forces 15 137 13 [1,3,0,9,0,8,0,6,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(661,p 0xc96941524e622394834518828c2),(23,p 0xb94941524e61e39482c418820c2),(392,p 0xb94941320e61e314824418820c2),(23,p 0xa94941320e61e314824418820c2),(44,p 0xa94941320e61a314824418820c2),(57,p 0xa94941120e61a314824418820c2),(22,p 0xa9294111ce616294824418820c2),(22,p 0xa9294111ce6162948),(45,p 0x29291e39cc),(23,p 0xa4a439ce)] ?_
  decide +kernel

theorem step12660 : Forces 15 137 12 [1,3,0,9,0,8,0,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step22920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22921⟩, True.intro⟩, step22922⟩, True.intro⟩, step22923⟩, True.intro⟩, step22924⟩, True.intro⟩, step22925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5559 : Forces 15 137 11 [1,3,0,9,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12655⟩, True.intro⟩, step12656⟩, True.intro⟩, step12657⟩, True.intro⟩, step12658⟩, True.intro⟩, step12659⟩, step12660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5560 : Forces 15 137 11 [1,3,0,9,0,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b3ae98941728e626414834618830c2),(1,p 0x1d398b3ac96941524e622394834618830c2),(2,p 0x1d398b3ab96941524e622394834518828c2),(3,p 0x1d398b32b94941320e61e314824418820c2),(3,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step12661 : Forces 15 137 12 [1,3,0,9,0,8,0,6,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12662 : Forces 15 137 12 [1,3,11,9,0,8,0,6,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step12663 : Forces 15 137 12 [1,3,0,9,11,8,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(111,p 0x75d74c4a0a94730939441c834618830c2),(556,p 0x75d64b4a0a92730839441c834618830c2),(222,p 0x75d5cb4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step12664 : Forces 15 137 12 [1,3,0,9,0,8,11,6,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12665 : Forces 15 137 12 [1,3,0,9,0,8,0,6,11,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step22926 : Forces 15 137 13 [1,3,0,9,0,8,0,6,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step22927 : Forces 15 137 13 [1,3,12,9,0,8,0,6,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22928 : Forces 15 137 13 [1,3,0,9,12,8,0,6,0,11,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22929 : Forces 15 137 13 [1,3,0,9,0,8,12,6,0,11,0,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d464b4a0524e29262241482c518828c2),(953,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step31582 : Forces 15 137 14 [1,3,0,9,0,8,0,6,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31583 : Forces 15 137 14 [1,3,13,9,0,8,0,6,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31584 : Forces 15 137 14 [1,3,0,9,13,8,0,6,12,11,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(278,p 0x1d396a18b48b5a0a94730939441c834618830c2),(277,p 0x1d396a18b48b5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step36681 : Forces 15 137 15 [1,3,0,9,0,8,13,6,12,11,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36682 : Forces 15 137 15 [1,3,14,9,0,8,13,6,12,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36683 : Forces 15 137 15 [1,3,0,9,14,8,13,6,12,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step36684 : Forces 15 137 15 [1,3,0,9,0,8,13,6,12,11,14,10,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step31585 : Forces 15 137 14 [1,3,0,9,0,8,13,6,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step36681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36682⟩, True.intro⟩, step36683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31586 : Forces 15 137 14 [1,3,0,9,0,8,0,6,12,11,13,10,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step22930 : Forces 15 137 13 [1,3,0,9,0,8,0,6,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step31582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31583⟩, True.intro⟩, step31584⟩, True.intro⟩, step31585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22931 : Forces 15 137 13 [1,3,0,9,0,8,0,6,0,11,12,10,5,2] [] Required := by
  refine priced 10000 [(661,p 0xc96941524e622394834518828c2),(23,p 0xb94941524e61e39482c418820c2),(392,p 0xb94941320e61e314824418820c2),(23,p 0xa94941320e61e314824418820c2),(44,p 0xa94941320e61a314824418820c2),(57,p 0xa94941120e61a314824418820c2),(22,p 0xa9294111ce616294824418820c2),(22,p 0xa9294111ce6162948),(45,p 0x29291e39cc),(23,p 0xa4a439ce)] ?_
  decide +kernel

theorem step12666 : Forces 15 137 12 [1,3,0,9,0,8,0,6,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step22926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22927⟩, True.intro⟩, step22928⟩, True.intro⟩, step22929⟩, True.intro⟩, step22930⟩, True.intro⟩, step22931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12667 : Forces 15 137 12 [1,3,0,9,0,8,0,6,0,0,11,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x32a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step5561 : Forces 15 137 11 [1,3,0,9,0,8,0,6,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12662⟩, True.intro⟩, step12663⟩, True.intro⟩, step12664⟩, True.intro⟩, step12665⟩, step12666⟩, step12667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2456 : Forces 15 137 10 [1,3,0,9,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5555⟩, True.intro⟩, step5556⟩, True.intro⟩, step5557⟩, True.intro⟩, step5558⟩, step5559⟩, step5560⟩, step5561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5562 : Forces 15 137 11 [1,3,0,0,9,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step5563 : Forces 15 137 11 [1,3,10,0,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(196,p 0x1d75d5cb4a0a92730939478c41862083102),(588,p 0x1d75d5cb4a0a92730839468c41862083102),(392,p 0x3abaa992940839c2108),(197,p 0x195d54c94a039ce),(1568,p 0x6575494a439ce)] ?_
  decide +kernel

theorem step5564 : Forces 15 137 11 [1,3,0,10,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d75d64b4a0a92730939441c834618830c2),(454,p 0x1d75d64b4a0a92730839439c834518828c2),(455,p 0xc6304a52)] ?_
  decide +kernel

theorem step5565 : Forces 15 137 11 [1,3,0,0,9,8,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step12668 : Forces 15 137 12 [1,3,0,0,9,8,0,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step12669 : Forces 15 137 12 [1,3,11,0,9,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0xebae98a48b520a94730939478c41862083102),(500,p 0xebae98a48b520a92730939468c41862083102),(166,p 0xebab96a48a520992730839468a41852082902),(334,p 0x3ab94a50739c2108),(1333,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step12670 : Forces 15 137 12 [1,3,0,11,9,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xebae98a48b520a92730939441c834618830c2),(313,p 0xebae98a48b520a92730839439c834518828c2),(312,p 0xebae96a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12671 : Forces 15 137 12 [1,3,0,0,9,8,11,6,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step12672 : Forces 15 137 12 [1,3,0,0,9,8,0,6,10,11,0,0,5,2] [] Required := by
  refine priced 9999 [(344,p 0xeba72d439691ab41728e614729134618830c2),(137,p 0xeba72d4396918b41528e612729134618830c2),(69,p 0xeba72d42d6916b41528e612729134618830c2),(137,p 0xeba72d42d6916b41528e612728f34618830c2),(516,p 0x1d2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step22932 : Forces 15 137 13 [1,3,0,0,9,8,0,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step22933 : Forces 15 137 13 [1,3,12,0,9,8,0,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step22934 : Forces 15 137 13 [1,3,0,12,9,8,0,6,10,0,11,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step22935 : Forces 15 137 13 [1,3,0,0,9,8,12,6,10,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step22936 : Forces 15 137 13 [1,3,0,0,9,8,0,6,10,12,11,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step22937 : Forces 15 137 13 [1,3,0,0,9,8,0,6,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step12673 : Forces 15 137 12 [1,3,0,0,9,8,0,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22933⟩, step22934⟩, True.intro⟩, True.intro⟩, step22935⟩, True.intro⟩, True.intro⟩, step22936⟩, True.intro⟩, step22937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12674 : Forces 15 137 12 [1,3,0,0,9,8,0,6,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5566 : Forces 15 137 11 [1,3,0,0,9,8,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12669⟩, step12670⟩, True.intro⟩, True.intro⟩, step12671⟩, True.intro⟩, True.intro⟩, step12672⟩, step12673⟩, step12674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12675 : Forces 15 137 12 [1,3,0,0,9,8,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22938 : Forces 15 137 13 [1,3,11,0,9,8,0,6,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step22939 : Forces 15 137 13 [1,3,11,12,9,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step22940 : Forces 15 137 13 [1,3,11,0,9,8,12,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a2e5a50292712930949478c41852082902),(834,p 0xeae5ad44c94a02108)] ?_
  decide +kernel

theorem step22941 : Forces 15 137 13 [1,3,11,0,9,8,0,6,12,10,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a1cb48c5a0b94730939478c41862083102),(615,p 0x75d396a18b48b5a0a94730939468c41862083102),(308,p 0xeae5ad44473982108),(308,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step22942 : Forces 15 137 13 [1,3,11,0,9,8,0,6,0,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step22943 : Forces 15 137 13 [1,3,11,0,9,8,0,6,0,10,0,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step12676 : Forces 15 137 12 [1,3,11,0,9,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22939⟩, True.intro⟩, True.intro⟩, step22940⟩, True.intro⟩, step22941⟩, True.intro⟩, step22942⟩, step22943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12677 : Forces 15 137 12 [1,3,0,11,9,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0a94730939441c834618830c2),(465,p 0xeba72d464b4a0a92730839439c834518828c2),(232,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12678 : Forces 15 137 12 [1,3,0,0,9,8,11,6,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step12679 : Forces 15 137 12 [1,3,0,0,9,8,0,6,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step12680 : Forces 15 137 12 [1,3,0,0,9,8,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step22944 : Forces 15 137 13 [1,3,0,0,9,8,0,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22945 : Forces 15 137 13 [1,3,12,0,9,8,0,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22946 : Forces 15 137 13 [1,3,0,12,9,8,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22947 : Forces 15 137 13 [1,3,0,0,9,8,12,6,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22948 : Forces 15 137 13 [1,3,0,0,9,8,0,6,12,10,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step22949 : Forces 15 137 13 [1,3,0,0,9,8,0,6,0,10,12,11,5,2] [] Required := by
  refine priced 10001 [(385,p 0xc96941524e610728f34518828c2),(384,p 0xc96941524e610728d2c518828c2),(385,p 0xb94941320e610728d24418820c2)] ?_
  decide +kernel

theorem step12681 : Forces 15 137 12 [1,3,0,0,9,8,0,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step22944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22945⟩, step22946⟩, True.intro⟩, True.intro⟩, step22947⟩, True.intro⟩, step22948⟩, True.intro⟩, step22949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5567 : Forces 15 137 11 [1,3,0,0,9,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12676⟩, step12677⟩, True.intro⟩, True.intro⟩, step12678⟩, True.intro⟩, step12679⟩, True.intro⟩, step12680⟩, step12681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12682 : Forces 15 137 12 [1,3,0,0,9,8,0,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22950 : Forces 15 137 13 [1,3,11,0,9,8,0,6,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step22951 : Forces 15 137 13 [1,3,11,12,9,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step22952 : Forces 15 137 13 [1,3,11,0,9,8,12,6,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x74e62ceae5a50292712930949478c41862083102),(313,p 0xe98c5974c94a02108),(1562,p 0x1ac6174c94a02108)] ?_
  decide +kernel

theorem step31587 : Forces 15 137 14 [1,3,11,0,9,8,0,6,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31588 : Forces 15 137 14 [1,3,11,13,9,8,0,6,12,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31589 : Forces 15 137 14 [1,3,11,0,9,8,13,6,12,0,10,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step31590 : Forces 15 137 14 [1,3,11,0,9,8,0,6,12,13,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc58e628a92730839468c41852082902),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step31591 : Forces 15 137 14 [1,3,11,0,9,8,0,6,12,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step22953 : Forces 15 137 13 [1,3,11,0,9,8,0,6,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31588⟩, True.intro⟩, True.intro⟩, step31589⟩, True.intro⟩, True.intro⟩, step31590⟩, True.intro⟩, step31591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22954 : Forces 15 137 13 [1,3,11,0,9,8,0,6,0,12,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step22955 : Forces 15 137 13 [1,3,11,0,9,8,0,6,0,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step12683 : Forces 15 137 12 [1,3,11,0,9,8,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22951⟩, True.intro⟩, True.intro⟩, step22952⟩, True.intro⟩, step22953⟩, step22954⟩, True.intro⟩, step22955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12684 : Forces 15 137 12 [1,3,0,11,9,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d64b4a0a92730939441c834618830c2),(313,p 0xe9cc59d64b4a0a92730839439c834518828c2),(312,p 0xe9cc59d5cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12685 : Forces 15 137 12 [1,3,0,0,9,8,11,6,0,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step12686 : Forces 15 137 12 [1,3,0,0,9,8,0,6,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step12687 : Forces 15 137 12 [1,3,0,0,9,8,0,6,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step22956 : Forces 15 137 13 [1,3,0,0,9,8,0,6,0,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3ac96941524e610728f34518828c2),(2,p 0x2eb94941320e60e728d24418820c2),(2,p 0x155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22957 : Forces 15 137 13 [1,3,12,0,9,8,0,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22958 : Forces 15 137 13 [1,3,0,12,9,8,0,6,0,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step22959 : Forces 15 137 13 [1,3,0,0,9,8,12,6,0,0,10,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22960 : Forces 15 137 13 [1,3,0,0,9,8,0,6,12,0,10,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step22961 : Forces 15 137 13 [1,3,0,0,9,8,0,6,0,12,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12688 : Forces 15 137 12 [1,3,0,0,9,8,0,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step22956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22957⟩, step22958⟩, True.intro⟩, True.intro⟩, step22959⟩, True.intro⟩, step22960⟩, step22961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5568 : Forces 15 137 11 [1,3,0,0,9,8,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12683⟩, step12684⟩, True.intro⟩, True.intro⟩, step12685⟩, True.intro⟩, step12686⟩, step12687⟩, True.intro⟩, step12688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5569 : Forces 15 137 11 [1,3,0,0,9,8,0,6,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2457 : Forces 15 137 10 [1,3,0,0,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5563⟩, step5564⟩, True.intro⟩, True.intro⟩, step5565⟩, True.intro⟩, step5566⟩, step5567⟩, step5568⟩, step5569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2458 : Forces 15 137 10 [1,3,0,0,0,8,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3aebab96940a49c524c44f2c518828c2),(238,p 0x3aebab96940a49c4a4c44f2c518828c2),(238,p 0x3aeaea94940949c4a4c44d24418820c2),(238,p 0x1d75754a4a04a4e3cb24418820c2),(239,p 0xeaeba64a503491c318818c2)] ?_
  decide +kernel

end Pure15L137
