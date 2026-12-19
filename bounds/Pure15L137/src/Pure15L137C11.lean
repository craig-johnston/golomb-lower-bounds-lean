import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1815 : Forces 15 137 10 [1,3,0,0,0,5,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c4a0c44f34518828c2),(2,p 0x75d5d754941c420c3cd24418820c2),(2,p 0x3abaaaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step1816 : Forces 15 137 10 [1,3,9,0,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step1817 : Forces 15 137 10 [1,3,0,9,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(192,p 0x3aebaeae520e29062641483c718838c2),(76,p 0x3aeb2baa520e250622394824418820c2),(153,p 0x3aeb2baa4a0e25061e394824418820c2),(307,p 0x3aeb2baa4a0e21061e394824418820c2),(498,p 0x3aeaebaa4a0e21061e314824418820c2),(153,p 0x3aeaeaaa4a0e21061e314824418820c2),(39,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step1818 : Forces 15 137 10 [1,3,0,0,9,5,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x3aebaeae5a0e29061282913c718838c2),(513,p 0x1d757553210710830b1c318818c2),(256,p 0xeaeaaa99083891c318818c2)] ?_
  decide +kernel

theorem step1819 : Forces 15 137 10 [1,3,0,0,0,5,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(415,p 0x3aebab96940a49c524c45134518828c2),(290,p 0x3aeb2b94940a49c4a4c44f24418820c2),(166,p 0x3aeb2b94940949c4a4c44b24418820c2),(291,p 0x3aeb2a94940949c4a4c44b24418820c2),(83,p 0xeb2ba64a5034b24418820c2),(83,p 0xeb2ba64a503491c318818c2),(83,p 0xeaeba64a503491c318818c2),(124,p 0x32bae4a522c91c318818c2)] ?_
  decide +kernel

theorem step1820 : Forces 15 137 10 [1,3,0,0,0,5,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 10003 [(96,p 0x3aeba729264b41c520c5513c718838c2),(143,p 0x3aeba72925cb41c520c4d13c718838c2),(96,p 0x3aeba72925ca41c520c4cf3c618830c2),(718,p 0x3aeb25a9254941c4a0c3cd24418820c2),(287,p 0x75754a52442103491c318818c2)] ?_
  decide +kernel

theorem step3404 : Forces 15 137 11 [1,3,0,0,0,5,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step3405 : Forces 15 137 11 [1,3,10,0,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10008 [(313,p 0x1d74e5a8eae5a0e29062678e41872083902),(625,p 0x1d64b5a8aa6420e21061e58841842082102),(312,p 0x3ab96b51544841c6922106),(1250,p 0xc96b5932108162108),(313,p 0x325ad64c8420294a),(1250,p 0x192d6b264210)] ?_
  decide +kernel

theorem step3406 : Forces 15 137 11 [1,3,0,10,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(92,p 0x1d74e5a8eae5a0e29062641483c718838c2),(275,p 0x1d74e5a8caa520e290622394834618830c2),(92,p 0x1d74e5a8baa520e290622394834518828c2),(91,p 0x1d74c5a8baa4a0e25061e394824418820c2),(551,p 0x1d74c5a8baa4a0e25061e314824418820c2),(92,p 0x1d74c5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step3407 : Forces 15 137 11 [1,3,0,0,10,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3408 : Forces 15 137 11 [1,3,0,0,0,5,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(105,p 0x1d74e5a8c96940a49c524c4d134618830c2),(211,p 0x1d74e5a8b96940a49c524c44f34518828c2),(842,p 0x1d74c5a8b94940949c4a4c44d24418820c2),(210,p 0x7592d6a2a4a503cb24418820c2),(106,p 0x1d5cb5a84a523491c318818c2)] ?_
  decide +kernel

theorem step3409 : Forces 15 137 11 [1,3,0,0,0,5,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 10003 [(74,p 0x1d74e5a872d264b41c5a0c5513c718838c2),(186,p 0x1d74e5a872d25cb41c520c4d13c718838c2),(75,p 0x1d74e5a872d25ca41c520c4cf3c618830c2),(706,p 0x1d74c5a85ad254941c4a0c3cd24418820c2),(297,p 0x74b5ac42103491c318818c2)] ?_
  decide +kernel

theorem step3410 : Forces 15 137 11 [1,3,0,0,0,5,7,0,0,9,10,0,6,2] [] Required := by
  refine priced 10003 [(374,p 0x1d398b1cc51d5cb41c5a0c4d13c718838c2),(104,p 0x1d398b1cc51754941c420c44d24418820c2),(105,p 0x1d398b1ac51754941c420c3cd24418820c2),(344,p 0x1d398b18c51754941c420c3cb24418820c2),(104,p 0x1d398b18c5174c941c420c3cb24418820c2),(30,p 0xe98c59544841c420c3c91c318818c2),(120,p 0xe98c59344841c420c3491c318818c2)] ?_
  decide +kernel

theorem step8012 : Forces 15 137 12 [1,3,0,0,0,5,7,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step8013 : Forces 15 137 12 [1,3,11,0,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(625,p 0x74e5a8baa4a0e21061e68841842082102),(937,p 0x64b5a8aa6420e21061e58841842082102),(469,p 0x5ad655321071a2108),(1094,p 0x16b59321081a2108)] ?_
  decide +kernel

theorem step8014 : Forces 15 137 12 [1,3,0,11,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x74e5a8caa520e290622394834518828c2),(1,p 0x74c5a8aaa4a0e21061e314824418820c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step8015 : Forces 15 137 12 [1,3,0,0,11,5,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step8016 : Forces 15 137 12 [1,3,0,0,0,5,7,11,0,9,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step28565 : Forces 15 137 14 [1,3,0,0,0,5,7,0,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step28566 : Forces 15 137 14 [1,3,13,0,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step35150 : Forces 15 137 15 [1,3,0,13,0,5,7,0,11,9,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35151 : Forces 15 137 15 [1,3,14,13,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35152 : Forces 15 137 15 [1,3,0,13,14,5,7,0,11,9,0,10,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step35153 : Forces 15 137 15 [1,3,0,13,0,5,7,14,11,9,0,10,6,2] [] Required := by
  refine priced 9999 [(784,p 0x3a72d42d692239482c518828c2),(392,p 0x3a62d42d691e314824418820c2),(197,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step35154 : Forces 15 137 15 [1,3,0,13,0,5,7,0,11,9,14,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28567 : Forces 15 137 14 [1,3,0,13,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step35150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35151⟩, True.intro⟩, step35152⟩, True.intro⟩, True.intro⟩, step35153⟩, True.intro⟩, True.intro⟩, step35154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28568 : Forces 15 137 14 [1,3,0,0,13,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step28569 : Forces 15 137 14 [1,3,0,0,0,5,7,13,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step28570 : Forces 15 137 14 [1,3,0,0,0,5,7,0,11,9,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step17054 : Forces 15 137 13 [1,3,0,0,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step28565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28566⟩, step28567⟩, step28568⟩, True.intro⟩, True.intro⟩, step28569⟩, True.intro⟩, True.intro⟩, step28570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8017 : Forces 15 137 12 [1,3,0,0,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step17054
  decide +kernel

theorem step8018 : Forces 15 137 12 [1,3,0,0,0,5,7,0,0,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step3411 : Forces 15 137 11 [1,3,0,0,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step8012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8013⟩, step8014⟩, step8015⟩, True.intro⟩, True.intro⟩, step8016⟩, step8017⟩, True.intro⟩, step8018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1821 : Forces 15 137 10 [1,3,0,0,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3405⟩, step3406⟩, step3407⟩, True.intro⟩, True.intro⟩, step3408⟩, step3409⟩, True.intro⟩, step3410⟩, step3411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1822 : Forces 15 137 10 [1,3,0,0,0,5,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 10007 [(320,p 0x3a731675d64b41c5a0c4d13c718838c2),(36,p 0x3a731675d5cb41c520c4d13c718838c2),(62,p 0x3a731675754941c4a0c44d24418820c2),(178,p 0x3a73166574c941c4a0c44d24418820c2),(480,p 0x3a73166574c941c420c3cb24418820c2),(8,p 0x3a63165d544841c420c3c91c318818c2),(107,p 0x358c2e9a2420e3491c318818c2)] ?_
  decide +kernel

theorem step1823 : Forces 15 137 10 [1,3,0,0,0,5,7,0,0,0,0,9,6,2] [] Required := by
  refine priced 9998 [(173,p 0x1d75d5ca41c520c4d13c718838c2),(130,p 0x1d75754a41c4a0c44f2c418820c2),(563,p 0x1d6d754941c4a0c3cf24418820c2),(173,p 0x1d65754941c4a0c3cf24418820c2),(43,p 0x1d6554c941c420c3cd24418820c2),(606,p 0xbaaaa2420e3491c318818c2)] ?_
  decide +kernel

theorem step1220 : Forces 15 137 9 [1,3,0,0,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step1815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1816⟩, step1817⟩, step1818⟩, True.intro⟩, True.intro⟩, step1819⟩, step1820⟩, step1821⟩, step1822⟩, step1823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step694 : Forces 15 137 8 [1,3,0,0,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1220
  decide +kernel

theorem step1824 : Forces 15 137 10 [1,3,0,0,0,5,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3412 : Forces 15 137 11 [1,3,9,0,0,5,0,7,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3413 : Forces 15 137 11 [1,3,9,10,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(48,p 0x1d75d74c4a0b9473131ca40e51862883142),(248,p 0x1d75d74b4a0b9473131ca40e51862883142),(49,p 0x1d75d74b4a0a94731118a40c51862883142),(169,p 0x1d75d5cb4a0992731118a40c51862883142),(103,p 0x75d65729282649cc3c62903146),(30,p 0x75d65729282641cc3c62903146),(103,p 0x75d65729282641cc3c62902946),(30,p 0xeb2baa5250448398314a),(521,p 0xeb2baa4a50448398314a),(30,p 0xeaebaa4a503c7398314a),(115,p 0xeaeaa64a503c7398314a)] ?_
  decide +kernel

theorem step3414 : Forces 15 137 11 [1,3,9,0,10,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(97,p 0x1d75d64b4a0a94730939478c41862083102),(289,p 0x1d75d64b4a0992730839468c41862083102),(97,p 0x1d75d5cb4a0992730839468c41862083102),(338,p 0x1d75d5ca4a0992730839468c41852082902),(49,p 0xeb2aaa4a504473982108),(628,p 0xeaeaaa4a504473982108),(48,p 0x3abaa992940739c2108),(966,p 0x175494a439ce)] ?_
  decide +kernel

theorem step3415 : Forces 15 137 11 [1,3,9,0,0,5,10,7,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1d75d5cb4a0524e29262278c41852082902),(555,p 0xebabae525025271e68841842082102),(556,p 0x7575d325281a2108)] ?_
  decide +kernel

theorem step8019 : Forces 15 137 12 [1,3,9,0,0,5,0,7,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step8020 : Forces 15 137 12 [1,3,9,11,0,5,0,7,10,0,0,0,6,2] [] Required := by
  refine priced 10002 [(189,p 0xebae98a48b520a9473111ca40c51862883142),(63,p 0xebae98a48b520992730f18a40c51862883142),(190,p 0xebac96a48b520992730f18a40c51862883142),(662,p 0x1d7572d4914a41320e61e3148),(726,p 0x3abaa5292447398314a),(1009,p 0x2e5294)] ?_
  decide +kernel

theorem step8021 : Forces 15 137 12 [1,3,9,0,11,5,0,7,10,0,0,0,6,2] [] Required := by
  refine priced 10000 [(633,p 0xebae96a48b520a94730939478c41862083102),(253,p 0xebab96a48a520992730839468a41842082102),(380,p 0x1b5ca52839ce),(1012,p 0xdae5294),(380,p 0x2e5294)] ?_
  decide +kernel

theorem step8022 : Forces 15 137 12 [1,3,9,0,0,5,11,7,10,0,0,0,6,2] [] Required := by
  refine priced 9999 [(85,p 0xebae9ca48b5205a8e29462678e41862083102),(342,p 0xebae9ca48b520528e29462678e41862083102),(171,p 0x3aeae5a9229481e68a41842082102),(513,p 0x3aeae5a9229481e58841842082102),(257,p 0x1d5d529491a2108)] ?_
  decide +kernel

theorem step8023 : Forces 15 137 12 [1,3,9,0,0,5,0,7,10,11,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0xeba72d4316916b41528e62268c41862083102),(333,p 0x3ac96b51120e61a48841842082102),(667,p 0x3ab96b5111ce61a2108),(333,p 0x5ad6)] ?_
  decide +kernel

theorem step35155 : Forces 15 137 15 [1,3,9,0,0,5,0,7,10,0,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step35156 : Forces 15 137 15 [1,3,9,14,0,5,0,7,10,0,11,0,6,2] [] Required := by
  refine priced 10000 [(132,p 0x74e62ce98a48b520a9273111ca40c51862883142),(65,p 0x74e62ce98a48b520992731118a40c51862883142),(132,p 0x74e62cc96a48b520992731118a40c51862883142),(1184,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step35157 : Forces 15 137 15 [1,3,9,0,14,5,0,7,10,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step35158 : Forces 15 137 15 [1,3,9,0,0,5,14,7,10,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step38428 : Forces 15 137 16 [1,3,9,0,0,5,0,7,10,14,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38429 : Forces 15 137 16 [1,3,9,15,0,5,0,7,10,14,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step40337 : Forces 15 137 17 [1,3,9,0,15,5,0,7,10,14,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40338 : Forces 15 137 17 [1,3,9,16,15,5,0,7,10,14,11,0,6,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step40339 : Forces 15 137 17 [1,3,9,0,15,5,16,7,10,14,11,0,6,2] [] Required := by
  refine priced 10002 [(357,p 0x1d398b1cc50c62478c41862083102),(1072,p 0x74e62c58841842082102)] ?_
  decide +kernel

theorem step40340 : Forces 15 137 17 [1,3,9,0,15,5,0,7,10,14,11,16,6,2] [] Required := by
  refine collision 8 10 11 14 24 ?_
  decide +kernel

theorem step38430 : Forces 15 137 16 [1,3,9,0,15,5,0,7,10,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step40337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40338⟩, True.intro⟩, True.intro⟩, step40339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38431 : Forces 15 137 16 [1,3,9,0,0,5,15,7,10,14,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b1e68841842082102)] ?_
  decide +kernel

theorem step38432 : Forces 15 137 16 [1,3,9,0,0,5,0,7,10,14,11,15,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x1320e61a58841842082102),(1666,p 0x1ce7162108)] ?_
  decide +kernel

theorem step35159 : Forces 15 137 15 [1,3,9,0,0,5,0,7,10,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step38428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38429⟩, step38430⟩, True.intro⟩, step38431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35160 : Forces 15 137 15 [1,3,9,0,0,5,0,7,10,0,11,14,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x172d4914a41320e61a58841842082102),(2857,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step28571 : Forces 15 137 14 [1,3,9,0,0,5,0,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step35155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35156⟩, step35157⟩, True.intro⟩, step35158⟩, True.intro⟩, True.intro⟩, step35159⟩, True.intro⟩, step35160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17055 : Forces 15 137 13 [1,3,9,0,0,5,0,7,10,0,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28571
  decide +kernel

theorem step8024 : Forces 15 137 12 [1,3,9,0,0,5,0,7,10,0,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17055
  decide +kernel

theorem step8025 : Forces 15 137 12 [1,3,9,0,0,5,0,7,10,0,0,11,6,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step3416 : Forces 15 137 11 [1,3,9,0,0,5,0,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8020⟩, step8021⟩, True.intro⟩, step8022⟩, True.intro⟩, True.intro⟩, step8023⟩, step8024⟩, step8025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8026 : Forces 15 137 12 [1,3,9,0,0,5,0,7,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step8027 : Forces 15 137 12 [1,3,9,11,0,5,0,7,0,10,0,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0xeba72d464b4a0a9473111ca40c51862883142),(208,p 0x3ae9cb51729282641cc3c62902946),(313,p 0x7572d6a2a5250447398294a),(312,p 0x1d5cb5a85252447398294a)] ?_
  decide +kernel

theorem step8028 : Forces 15 137 12 [1,3,9,0,11,5,0,7,0,10,0,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0xeba72d45cb4a0a92730839478c41862083102),(715,p 0x7572d6a2a4a504483982108),(1428,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step8029 : Forces 15 137 12 [1,3,9,0,0,5,11,7,0,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step8030 : Forces 15 137 12 [1,3,9,0,0,5,0,7,11,10,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0xeba72d4316916b41528e62268c41862083102),(333,p 0x3ac96b51120e61a48841842082102),(667,p 0x3ab96b5111ce61a2108),(333,p 0x5ad6)] ?_
  decide +kernel

theorem step35161 : Forces 15 137 15 [1,3,9,0,0,5,0,7,0,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step35162 : Forces 15 137 15 [1,3,9,14,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62c731464b4a0a92731118a40c51862883142),(715,p 0x1d318b2a4a50447398314a)] ?_
  decide +kernel

theorem step35163 : Forces 15 137 15 [1,3,9,0,14,5,0,7,0,10,11,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e62c73145cb4a0a92730839468c41852082902),(477,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step35164 : Forces 15 137 15 [1,3,9,0,0,5,14,7,0,10,11,0,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step35165 : Forces 15 137 15 [1,3,9,0,0,5,0,7,14,10,11,0,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step35166 : Forces 15 137 15 [1,3,9,0,0,5,0,7,0,10,11,14,6,2] [] Required := by
  refine priced 10001 [(417,p 0xb96941324e62268c41852082902),(833,p 0xb94941120e61e68841842082102),(833,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step28572 : Forces 15 137 14 [1,3,9,0,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step35161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35162⟩, step35163⟩, True.intro⟩, step35164⟩, True.intro⟩, step35165⟩, True.intro⟩, True.intro⟩, step35166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17056 : Forces 15 137 13 [1,3,9,0,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28572
  decide +kernel

theorem step8031 : Forces 15 137 12 [1,3,9,0,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17056
  decide +kernel

theorem step8032 : Forces 15 137 12 [1,3,9,0,0,5,0,7,0,10,0,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x74b5a8a94941120e61a58841842082102),(714,p 0xb5aca9294111ce61a2108),(2143,p 0xb5ac4a521ce71a2108)] ?_
  decide +kernel

theorem step3417 : Forces 15 137 11 [1,3,9,0,0,5,0,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8027⟩, step8028⟩, True.intro⟩, step8029⟩, True.intro⟩, step8030⟩, True.intro⟩, step8031⟩, step8032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8033 : Forces 15 137 12 [1,3,9,0,0,5,0,7,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step8034 : Forces 15 137 12 [1,3,9,11,0,5,0,7,0,0,10,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0xe9cc59d5cb4a0a9273111ca40c51862883142),(371,p 0x3a73165d729282641cc3462902946),(1111,p 0x1d318b2ea94941120e61a2948)] ?_
  decide +kernel

theorem step8035 : Forces 15 137 12 [1,3,9,0,11,5,0,7,0,0,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc59b5cb4a0992730839468c41852082902),(1,p 0x18c61525291e39cc),(1,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step8036 : Forces 15 137 12 [1,3,9,0,0,5,11,7,0,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x18c6152529162108)] ?_
  decide +kernel

theorem step35167 : Forces 15 137 15 [1,3,9,0,0,5,0,7,11,0,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step35168 : Forces 15 137 15 [1,3,9,14,0,5,0,7,11,0,10,0,6,2] [] Required := by
  refine priced 10000 [(132,p 0x74e62ce98a48b520a9273111ca40c51862883142),(65,p 0x74e62ce98a48b520992731118a40c51862883142),(132,p 0x74e62cc96a48b520992731118a40c51862883142),(1184,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step38433 : Forces 15 137 16 [1,3,9,0,14,5,0,7,11,0,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step38434 : Forces 15 137 16 [1,3,9,15,14,5,0,7,11,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38435 : Forces 15 137 16 [1,3,9,0,14,5,15,7,11,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x74e62cb96a48a52068841842082102)] ?_
  decide +kernel

theorem step40341 : Forces 15 137 17 [1,3,9,0,14,5,0,7,11,15,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40342 : Forces 15 137 17 [1,3,9,16,14,5,0,7,11,15,10,0,6,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step42038 : Forces 15 137 18 [1,3,9,0,14,5,16,7,11,15,10,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42039 : Forces 15 137 18 [1,3,9,17,14,5,16,7,11,15,10,0,6,2] [] Required := by
  refine collision 3 6 8 11 36 ?_
  decide +kernel

theorem step42040 : Forces 15 137 18 [1,3,9,0,14,5,16,7,11,15,10,17,6,2] [] Required := by
  refine collision 9 11 11 14 25 ?_
  decide +kernel

theorem step40343 : Forces 15 137 17 [1,3,9,0,14,5,16,7,11,15,10,0,6,2] [] Required := by
  refine splitGap ?_ step42038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40344 : Forces 15 137 17 [1,3,9,0,14,5,0,7,11,15,10,16,6,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step38436 : Forces 15 137 16 [1,3,9,0,14,5,0,7,11,15,10,0,6,2] [] Required := by
  refine splitGap ?_ step40341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40342⟩, True.intro⟩, True.intro⟩, step40343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40345 : Forces 15 137 17 [1,3,9,0,14,5,0,7,11,0,10,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a48b520a92730839478c41852082902),(2,p 0xb96a48a520990730739468841842082102),(2,p 0x2a52924473982108)] ?_
  decide +kernel

theorem step40346 : Forces 15 137 17 [1,3,9,16,14,5,0,7,11,0,10,15,6,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step40347 : Forces 15 137 17 [1,3,9,0,14,5,16,7,11,0,10,15,6,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step42041 : Forces 15 137 18 [1,3,9,0,14,5,0,7,11,16,10,15,6,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step42042 : Forces 15 137 18 [1,3,9,17,14,5,0,7,11,16,10,15,6,2] [] Required := by
  refine collision 3 5 10 13 31 ?_
  decide +kernel

theorem step42558 : Forces 15 137 21 [1,3,9,0,14,5,17,7,11,16,10,15,6,2] [20] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step42559 : Forces 15 137 21 [1,3,9,20,14,5,17,7,11,16,10,15,6,2] [] Required := by
  refine collision 0 4 10 14 33 ?_
  decide +kernel

theorem step42547 : Forces 15 137 20 [1,3,9,0,14,5,17,7,11,16,10,15,6,2] [] Required := by
  refine splitGap ?_ step42558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42455 : Forces 15 137 19 [1,3,9,0,14,5,17,7,11,16,10,15,6,2] [] Required := by
  refine advance 4 6 ?_ step42547
  decide +kernel

theorem step42043 : Forces 15 137 18 [1,3,9,0,14,5,17,7,11,16,10,15,6,2] [] Required := by
  refine advance 7 9 ?_ step42455
  decide +kernel

theorem step40348 : Forces 15 137 17 [1,3,9,0,14,5,0,7,11,16,10,15,6,2] [] Required := by
  refine splitGap ?_ step42041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42042⟩, True.intro⟩, True.intro⟩, step42043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38437 : Forces 15 137 16 [1,3,9,0,14,5,0,7,11,0,10,15,6,2] [] Required := by
  refine splitGap ?_ step40345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40346⟩, True.intro⟩, True.intro⟩, step40347⟩, True.intro⟩, True.intro⟩, step40348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35169 : Forces 15 137 15 [1,3,9,0,14,5,0,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step38433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38434⟩, True.intro⟩, True.intro⟩, step38435⟩, True.intro⟩, True.intro⟩, step38436⟩, True.intro⟩, step38437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35170 : Forces 15 137 15 [1,3,9,0,0,5,14,7,11,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step38438 : Forces 15 137 16 [1,3,9,0,0,5,0,7,11,14,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38439 : Forces 15 137 16 [1,3,9,15,0,5,0,7,11,14,10,0,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step40349 : Forces 15 137 17 [1,3,9,0,15,5,0,7,11,14,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40350 : Forces 15 137 17 [1,3,9,16,15,5,0,7,11,14,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step42044 : Forces 15 137 18 [1,3,9,0,15,5,16,7,11,14,10,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42045 : Forces 15 137 18 [1,3,9,17,15,5,16,7,11,14,10,0,6,2] [] Required := by
  refine collision 3 5 7 10 32 ?_
  decide +kernel

theorem step42046 : Forces 15 137 18 [1,3,9,0,15,5,16,7,11,14,10,17,6,2] [] Required := by
  refine collision 8 10 11 14 25 ?_
  decide +kernel

theorem step40351 : Forces 15 137 17 [1,3,9,0,15,5,16,7,11,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step42044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40352 : Forces 15 137 17 [1,3,9,0,15,5,0,7,11,14,10,16,6,2] [] Required := by
  refine collision 9 11 11 14 24 ?_
  decide +kernel

theorem step38440 : Forces 15 137 16 [1,3,9,0,15,5,0,7,11,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step40349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40350⟩, True.intro⟩, True.intro⟩, step40351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38441 : Forces 15 137 16 [1,3,9,0,0,5,15,7,11,14,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b1e68841842082102)] ?_
  decide +kernel

theorem step38442 : Forces 15 137 16 [1,3,9,0,0,5,0,7,11,14,10,15,6,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step35171 : Forces 15 137 15 [1,3,9,0,0,5,0,7,11,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step38438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38439⟩, step38440⟩, True.intro⟩, step38441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35172 : Forces 15 137 15 [1,3,9,0,0,5,0,7,11,0,10,14,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x172d4914a41320e61a58841842082102),(2857,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step28573 : Forces 15 137 14 [1,3,9,0,0,5,0,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step35167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35168⟩, step35169⟩, True.intro⟩, step35170⟩, True.intro⟩, True.intro⟩, step35171⟩, True.intro⟩, step35172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17057 : Forces 15 137 13 [1,3,9,0,0,5,0,7,11,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28573
  decide +kernel

theorem step8037 : Forces 15 137 12 [1,3,9,0,0,5,0,7,11,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17057
  decide +kernel

theorem step35173 : Forces 15 137 15 [1,3,9,0,0,5,0,7,0,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step35174 : Forces 15 137 15 [1,3,9,14,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62c731464b4a0a92731118a40c51862883142),(715,p 0x1d318b2a4a50447398314a)] ?_
  decide +kernel

theorem step35175 : Forces 15 137 15 [1,3,9,0,14,5,0,7,0,11,10,0,6,2] [] Required := by
  refine priced 5001 [(484,p 0x74e62c73145cb4a0a92730839468c41852082902),(161,p 0x1d318b2a4a504483982108)] ?_
  decide +kernel

theorem step35176 : Forces 15 137 15 [1,3,9,0,0,5,14,7,0,11,10,0,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step35177 : Forces 15 137 15 [1,3,9,0,0,5,0,7,14,11,10,0,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step35178 : Forces 15 137 15 [1,3,9,0,0,5,0,7,0,11,10,14,6,2] [] Required := by
  refine priced 10001 [(417,p 0xb96941324e62268c41852082902),(833,p 0xb94941120e61e68841842082102),(833,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step28574 : Forces 15 137 14 [1,3,9,0,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step35173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35174⟩, step35175⟩, True.intro⟩, step35176⟩, True.intro⟩, step35177⟩, True.intro⟩, True.intro⟩, step35178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17058 : Forces 15 137 13 [1,3,9,0,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28574
  decide +kernel

theorem step8038 : Forces 15 137 12 [1,3,9,0,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17058
  decide +kernel

theorem step8039 : Forces 15 137 12 [1,3,9,0,0,5,0,7,0,0,10,11,6,2] [] Required := by
  refine priced 10004 [(423,p 0x3ab96941324e62268c41862083102),(211,p 0x32b94941120e61e68841842082102),(281,p 0x32b94941120e61a58841842082102),(212,p 0x32a92941120e61a58841842082102),(1197,p 0x2e99294111ce61a2108)] ?_
  decide +kernel

theorem step3418 : Forces 15 137 11 [1,3,9,0,0,5,0,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8034⟩, step8035⟩, True.intro⟩, step8036⟩, True.intro⟩, step8037⟩, step8038⟩, True.intro⟩, step8039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3419 : Forces 15 137 11 [1,3,9,0,0,5,0,7,0,0,0,10,6,2] [] Required := by
  refine priced 10003 [(385,p 0xebac96941324e62268c41862083102),(384,p 0xeb2a94941120e61e68841842082102),(385,p 0xeb2a94941120e61a58841842082102),(1154,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step1825 : Forces 15 137 10 [1,3,9,0,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3413⟩, step3414⟩, True.intro⟩, step3415⟩, True.intro⟩, step3416⟩, step3417⟩, step3418⟩, step3419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1826 : Forces 15 137 10 [1,3,0,9,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(122,p 0x3aebae98941528e626414834618830c2),(366,p 0x3aebac96941528e622414834618830c2),(284,p 0x3aeb2b94941324e61e314824418820c2),(122,p 0x3aeb2b94941320e61a314824418820c2),(285,p 0x3aeaea94941320e61a314824418820c2),(203,p 0xc6305294)] ?_
  decide +kernel

theorem step1827 : Forces 15 137 10 [1,3,0,0,9,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(142,p 0x3aebae98941528e612729134618830c2),(142,p 0x3aebac96941528e612728f34618830c2),(425,p 0x3aebac96941524e612728f34618830c2),(142,p 0x3aeaea92941120e60e728b1c318818c2),(355,p 0x1d6575494a088e73091c318818c2)] ?_
  decide +kernel

theorem step1828 : Forces 15 137 10 [1,3,0,0,0,5,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(415,p 0x3aebab96940a49c524c45134518828c2),(290,p 0x3aeb2b94940a49c4a4c44f24418820c2),(166,p 0x3aeb2b94940949c4a4c44b24418820c2),(291,p 0x3aeb2a94940949c4a4c44b24418820c2),(83,p 0xeb2ba64a5034b24418820c2),(83,p 0xeb2ba64a503491c318818c2),(83,p 0xeaeba64a503491c318818c2),(124,p 0x32bae4a522c91c318818c2)] ?_
  decide +kernel

end Pure15L137
