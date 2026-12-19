import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88170 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,0,10,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c9683954cf34618830c2),(4,p 0x8506b083566cc524b96839544f34618830c2),(12,p 0x8506b073566cc524b94839344f34518828c2),(8,p 0x426b5864b524a9283913cb24418820c2),(4,p 0x6b5a5ca524890838f3491c318818c2),(2,p 0x6b5a294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88171 : Forces 17 181 15 [1,3,14,0,0,0,8,0,9,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084206962108)] ?_
  decide +kernel

theorem step88172 : Forces 17 181 15 [1,3,0,14,0,0,8,0,9,0,10,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925ca41c99e39482c518828c2),(1,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step88173 : Forces 17 181 15 [1,3,0,0,14,0,8,0,9,0,10,12,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x42835841ab3262925ca41c990628f2c518828c2),(1,p 0xd6b4b94a49321070e63091c318818c2),(2,p 0xa528421018c61218c6),(2,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step88174 : Forces 17 181 15 [1,3,0,0,0,14,8,0,9,0,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step88175 : Forces 17 181 15 [1,3,0,0,0,0,8,14,9,0,10,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step88176 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,14,10,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58d6a8b96839344f2c518828c2),(666,p 0xd6b4990838f2c91c318818c2),(667,p 0x35ad10840f2c91c318818c2),(1333,p 0x6962108),(667,p 0x162108)] ?_
  decide +kernel

theorem step88177 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,0,10,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c9683954cf34618830c2),(4,p 0x6cc524b96839544f34618830c2),(12,p 0x6cc524b94839344f34518828c2),(8,p 0x64b524a9283913cb24418820c2),(4,p 0x5ca524890838f3491c318818c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71400 : Forces 17 181 14 [1,3,0,0,0,0,8,0,9,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88171⟩, step88172⟩, step88173⟩, step88174⟩, True.intro⟩, step88175⟩, True.intro⟩, step88176⟩, True.intro⟩, True.intro⟩, step88177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52674 : Forces 17 181 13 [1,3,0,0,0,0,8,0,9,0,10,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71400
  decide +kernel

theorem step52675 : Forces 17 181 13 [1,3,0,0,0,0,8,0,9,0,10,0,12,6,5,2] [] Required := by
  refine priced 10001 [(488,p 0x4283166cc524b96839344f2c518828c2),(488,p 0x3a63165cb52499283913cb24418820c2),(487,p 0x3663165ca524992838f3cb24318818c2),(244,p 0x6318294a10840d2c91c318818c2),(976,p 0xa5286962108)] ?_
  decide +kernel

theorem step11751 : Forces 17 181 11 [1,3,0,0,0,0,8,0,9,0,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0d61d64c524b94839344f2c518828c2),(477,p 0x6b5a655294910840f2c91c318818c2),(476,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11752 : Forces 17 181 11 [1,3,0,0,0,0,8,0,9,0,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x86184c524c9683954cf34618830c2),(51,p 0x8616cc524b96839544f34618830c2),(100,p 0x85f64c524b96839344f34518828c2),(244,p 0x85d64c524b94839344f34518828c2),(99,p 0x85d64c524b94839344f2c518828c2),(300,p 0x75964b524a9283913cd24418820c2),(191,p 0x6595ca524990838f34b24318818c2),(4,p 0x6595ca524990838f34b1c318818c2),(4,p 0x6595ca524890838f34b1c318818c2),(144,p 0x6595ca524890838f3491c318818c2),(78,p 0x657294a10840d2c91c318818c2),(27,p 0xcae529421081a59218c6)] ?_
  decide +kernel

theorem step11753 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,9,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32c9683954cf34618830c2),(4,p 0x21861356a32b96839544f34618830c2),(12,p 0x2185d356a32b94839344f34518828c2),(8,p 0x216d9316a2ea9283913cb24418820c2),(4,p 0x1b6592d6a2a890838f3491c318818c2),(2,p 0x1b64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11754 : Forces 17 181 11 [1,3,10,0,0,0,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step52676 : Forces 17 181 13 [1,3,0,10,0,0,8,0,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41caa6394834618830c2),(4,p 0x10c309ab5195cb41caa2394834618830c2),(12,p 0x10c2e9ab5195ca41c9a2394834518828c2),(8,p 0x10b6c98b51754941c89e294824418820c2),(4,p 0x36cb25ad455121071e314a1c318818c2),(2,p 0x36c96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step52677 : Forces 17 181 13 [1,3,12,10,0,0,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x86184e5a8db25a0e55320a41051872883942),(114,p 0x86184d5a8db25a0e5531ca40e51872883942),(18,p 0x86184d5a8cb25a0e5531ca40e51872883942),(246,p 0x86174d5a8cae520e55118a40c51862883142),(13,p 0x86174d5a8cae520e4d118a40c51852882942),(42,p 0x85d6cc5a8bae4a0e44f18a40a51852882942),(464,p 0x2175b316a2ea9283913c52902946),(41,p 0x216db316a2ea9283913c52902946),(5,p 0x1d6d9316a2a990838f3452902946),(36,p 0x1b6d9316a2a990838f3452902946),(5,p 0x1b6d92d6a2a990838f3452902946),(39,p 0x1b6592d6a2a990838f3452902946),(4,p 0x36cb25ad455321071e314a),(41,p 0x36cb25ad455321071e294a),(91,p 0x36cb25ad44d121071a294a),(5,p 0xdb262d64d121071a294a),(986,p 0x36c96b59321081a294a),(135,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step52678 : Forces 17 181 13 [1,3,0,10,12,0,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(143,p 0x86184e5a8cae5a0e54931441883c718838c2),(143,p 0x86174d5a8cae520e4c8314398834518828c2),(714,p 0x8616cc5a8cae520e44831439882c518828c2),(143,p 0x5ad64c8420318c),(143,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step52679 : Forces 17 181 13 [1,3,0,10,0,12,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(256,p 0x86184f5a8cb25a0e29062641483c718838c2),(1026,p 0x85d64c5a8baa4a0e21061e314824418820c2),(256,p 0xc96b5894a4294a),(513,p 0x325ad6)] ?_
  decide +kernel

theorem step52680 : Forces 17 181 13 [1,3,0,10,0,0,8,12,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x86174c5a8c96940a49c9a239482c518828c2),(1,p 0x85d64c5a8b94940949c89e31482c418820c2),(1,p 0x64b5ac318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step52681 : Forces 17 181 13 [1,3,0,10,0,0,8,0,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x8616cc5a862d254a41c99e39482c518828c2),(666,p 0x85d64c5a85ad254a41c89e314824418820c2),(667,p 0x192d6b1a294a),(1333,p 0x5ad6)] ?_
  decide +kernel

end Pure17L181
