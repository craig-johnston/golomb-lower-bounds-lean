import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3069 : Forces 15 137 10 [1,6,8,0,0,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa9a278c41852082902),(2,p 0x75d5cb524aa689e68841842082102),(2,p 0x75754a5249a279a2108)] ?_
  decide +kernel

theorem step3070 : Forces 15 137 10 [1,6,8,9,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3aeba72925d55531ca40c51862883142),(23809,p 0x3aeba72925d55531ca40c51852882942),(11905,p 0x3aeba72925d54d31ca40c51852882942),(47619,p 0xebab96a4954d13c62902946),(11905,p 0xebab96a4954d13c52902946),(11905,p 0x75754a5249a679a2948),(11904,p 0x1d5d529492689e314a)] ?_
  decide +kernel

theorem step7538 : Forces 15 137 11 [1,6,8,0,9,0,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step7539 : Forces 15 137 11 [1,6,8,10,9,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step7540 : Forces 15 137 11 [1,6,8,0,9,10,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(111,p 0x1d75d39492eb94730939478c41862083102),(445,p 0x1d75d39492ea92730939478c41862083102),(333,p 0x1d7572d492a992730739468a41842082102),(444,p 0xeaea94a4934473982108)] ?_
  decide +kernel

theorem step16604 : Forces 15 137 12 [1,6,8,0,9,0,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16605 : Forces 15 137 12 [1,6,8,11,9,0,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step28275 : Forces 15 137 13 [1,6,8,0,9,11,10,0,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step28276 : Forces 15 137 13 [1,6,8,12,9,11,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step28277 : Forces 15 137 13 [1,6,8,0,9,11,10,12,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(256,p 0x3aeba72922d4816a38a51878e41862083102),(513,p 0x1d7572d4916a40a51c68c41852082902),(1282,p 0x75754a5242108)] ?_
  decide +kernel

theorem step28278 : Forces 15 137 13 [1,6,8,0,9,11,10,0,4,12,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step35026 : Forces 15 137 14 [1,6,8,0,9,11,10,0,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35027 : Forces 15 137 14 [1,6,8,13,9,11,10,0,4,0,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step35028 : Forces 15 137 14 [1,6,8,0,9,11,10,13,4,0,12,0,3,2] [] Required := by
  refine priced 9999 [(400,p 0x1d398b3a72922d4816a38a51878e41862083102),(533,p 0x74e62cb96a48a52068a41842082102),(667,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35029 : Forces 15 137 14 [1,6,8,0,9,11,10,0,4,13,12,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a7316398a1cc4972d0714830941478e41862083102),(666,p 0x731844841c2108)] ?_
  decide +kernel

theorem step35030 : Forces 15 137 14 [1,6,8,0,9,11,10,0,4,0,12,13,3,2] [] Required := by
  refine collision 4 7 10 14 30 ?_
  decide +kernel

theorem step28279 : Forces 15 137 13 [1,6,8,0,9,11,10,0,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step35026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35028⟩, True.intro⟩, step35029⟩, True.intro⟩, step35030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28280 : Forces 15 137 13 [1,6,8,0,9,11,10,0,4,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16606 : Forces 15 137 12 [1,6,8,0,9,11,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28277⟩, True.intro⟩, step28278⟩, step28279⟩, step28280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16607 : Forces 15 137 12 [1,6,8,0,9,0,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step16608 : Forces 15 137 12 [1,6,8,0,9,0,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step28281 : Forces 15 137 13 [1,6,8,0,9,0,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28282 : Forces 15 137 13 [1,6,8,12,9,0,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step35031 : Forces 15 137 14 [1,6,8,0,9,12,10,0,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35032 : Forces 15 137 14 [1,6,8,13,9,12,10,0,4,0,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step35033 : Forces 15 137 14 [1,6,8,0,9,12,10,13,4,0,11,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x1d398b3a72922d4816a38a51878e41862083102),(741,p 0x74e62cb96a48a52058a41842082102),(370,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35034 : Forces 15 137 14 [1,6,8,0,9,12,10,0,4,13,11,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a7316398a1cc4972d0714830941478e41862083102),(666,p 0x731844841c2108)] ?_
  decide +kernel

theorem step35035 : Forces 15 137 14 [1,6,8,0,9,12,10,0,4,0,11,13,3,2] [] Required := by
  refine priced 11 [(2,p 0x2e5a924c941c58841842082102),(1,p 0x2a52924c841c2108)] ?_
  decide +kernel

theorem step28283 : Forces 15 137 13 [1,6,8,0,9,12,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step35031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35033⟩, True.intro⟩, step35034⟩, True.intro⟩, step35035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28284 : Forces 15 137 13 [1,6,8,0,9,0,10,12,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(149,p 0x74e62ce9ca48b5205a8e54931478c41862083102),(150,p 0x74e62ce9ca48b5205a8e4c931468a41852082902),(149,p 0x74e62cc96a48b520528e4c831468a41852082902),(895,p 0x3a73165cb52452904c731458a41842082102)] ?_
  decide +kernel

theorem step28285 : Forces 15 137 13 [1,6,8,0,9,0,10,0,4,12,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28286 : Forces 15 137 13 [1,6,8,0,9,0,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16609 : Forces 15 137 12 [1,6,8,0,9,0,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28282⟩, True.intro⟩, step28283⟩, True.intro⟩, step28284⟩, True.intro⟩, step28285⟩, True.intro⟩, step28286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16610 : Forces 15 137 12 [1,6,8,0,9,0,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7541 : Forces 15 137 11 [1,6,8,0,9,0,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16605⟩, True.intro⟩, step16606⟩, True.intro⟩, step16607⟩, True.intro⟩, step16608⟩, step16609⟩, step16610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7542 : Forces 15 137 11 [1,6,8,0,9,0,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step7543 : Forces 15 137 11 [1,6,8,0,9,0,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step16611 : Forces 15 137 12 [1,6,8,0,9,0,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step16612 : Forces 15 137 12 [1,6,8,11,9,0,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step28287 : Forces 15 137 13 [1,6,8,0,9,11,0,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step28288 : Forces 15 137 13 [1,6,8,12,9,11,0,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step35036 : Forces 15 137 14 [1,6,8,0,9,11,12,0,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35037 : Forces 15 137 14 [1,6,8,13,9,11,12,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step35038 : Forces 15 137 14 [1,6,8,0,9,11,12,13,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(351,p 0x1d398b3a72922d4816a38a51878c41862083102),(877,p 0x74e62cb96a48a52058a41842082102),(176,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35039 : Forces 15 137 14 [1,6,8,0,9,11,12,0,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step35040 : Forces 15 137 14 [1,6,8,0,9,11,12,0,4,0,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step28289 : Forces 15 137 13 [1,6,8,0,9,11,12,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step35036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35038⟩, True.intro⟩, step35039⟩, True.intro⟩, step35040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28290 : Forces 15 137 13 [1,6,8,0,9,11,0,12,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(351,p 0x74e62ce9ca48b520b94730939478c41862083102),(877,p 0x74e62cb96a48a520990730739458a41842082102),(176,p 0xe630a94a48739c2108)] ?_
  decide +kernel

theorem step28291 : Forces 15 137 13 [1,6,8,0,9,11,0,0,4,12,10,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x74e62c7314398932b94730939478c41862083102),(172,p 0x74e62c731439892ea92730839478c41852082902),(173,p 0x74e62c731431892ea92730839478c41852082902),(172,p 0x74e62c731431892ea92730839468c41852082902)] ?_
  decide +kernel

theorem step28292 : Forces 15 137 13 [1,6,8,0,9,11,0,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16613 : Forces 15 137 12 [1,6,8,0,9,11,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step28287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28288⟩, True.intro⟩, True.intro⟩, step28289⟩, step28290⟩, True.intro⟩, step28291⟩, True.intro⟩, step28292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16614 : Forces 15 137 12 [1,6,8,0,9,0,11,0,4,0,10,0,3,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc59d39492e5a0e4c931478c41862083102),(1,p 0xe9cc59d39492e520e4c931478c41852082902),(1,p 0xe9cc5972d492a4a0e4c731458a41842082102),(2,p 0xe9cc5972d492a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step16615 : Forces 15 137 12 [1,6,8,0,9,0,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step16616 : Forces 15 137 12 [1,6,8,0,9,0,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step16617 : Forces 15 137 12 [1,6,8,0,9,0,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7544 : Forces 15 137 11 [1,6,8,0,9,0,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16612⟩, True.intro⟩, step16613⟩, step16614⟩, step16615⟩, True.intro⟩, step16616⟩, True.intro⟩, step16617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7545 : Forces 15 137 11 [1,6,8,0,9,0,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step3071 : Forces 15 137 10 [1,6,8,0,9,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7539⟩, True.intro⟩, step7540⟩, step7541⟩, step7542⟩, True.intro⟩, step7543⟩, step7544⟩, step7545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3072 : Forces 15 137 10 [1,6,8,0,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(444,p 0x3aeba72925d528e62678c41862083102),(223,p 0x3aeae5a9255324e61e68a41842082102),(222,p 0x3aeae5a9255320e61e68841842082102),(222,p 0x3aeae5a9255320e61e58841842082102),(222,p 0x3abaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step7546 : Forces 15 137 11 [1,6,8,0,0,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7547 : Forces 15 137 11 [1,6,8,10,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(96,p 0x1d75d39492e5a0e55320a40e51872883942),(385,p 0x1d75d2d492a520e4cf1ca40c51852882942),(384,p 0x75d5cb524a9483913c62902946),(385,p 0x3aeae5a9254941c89e2948),(192,p 0x3acae52924c841c79a2948)] ?_
  decide +kernel

theorem step16618 : Forces 15 137 12 [1,6,8,0,10,0,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16619 : Forces 15 137 12 [1,6,8,11,10,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16620 : Forces 15 137 12 [1,6,8,0,10,11,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0xebae9ca4972d0714830941478e41862083102),(741,p 0x75d5cb524a92838841858a41842082102),(370,p 0xeaea94a4894202108)] ?_
  decide +kernel

theorem step16621 : Forces 15 137 12 [1,6,8,0,10,0,9,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step16622 : Forces 15 137 12 [1,6,8,0,10,0,9,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step16623 : Forces 15 137 12 [1,6,8,0,10,0,9,0,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e54931478c41862083102),(209,p 0xe9cc59d39492e520e4c931478c41852082902),(833,p 0xe9cc5972d492a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step16624 : Forces 15 137 12 [1,6,8,0,10,0,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7548 : Forces 15 137 11 [1,6,8,0,10,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16619⟩, True.intro⟩, step16620⟩, True.intro⟩, step16621⟩, True.intro⟩, step16622⟩, step16623⟩, step16624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7549 : Forces 15 137 11 [1,6,8,0,0,10,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x1d75d39492e5a0e29062678e41862083102),(741,p 0x1d7572d492a4a0e21061e58a41842082102),(370,p 0x3abaa529225081a2108)] ?_
  decide +kernel

theorem step7550 : Forces 15 137 11 [1,6,8,0,0,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step7551 : Forces 15 137 11 [1,6,8,0,0,0,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step7552 : Forces 15 137 11 [1,6,8,0,0,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7553 : Forces 15 137 11 [1,6,8,0,0,0,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step3073 : Forces 15 137 10 [1,6,8,0,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7547⟩, step7548⟩, step7549⟩, True.intro⟩, step7550⟩, True.intro⟩, step7551⟩, step7552⟩, step7553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3074 : Forces 15 137 10 [1,6,8,0,0,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(253,p 0x3aeba729231482eaa678c41862083102),(253,p 0x3aeb25a922d482a9a268a41852082902),(253,p 0x3aeae5a9229482699e68a41842082102),(380,p 0x3aeae5a9229482689e58a41842082102),(380,p 0x1d5d529491e69a2108)] ?_
  decide +kernel

theorem step3075 : Forces 15 137 10 [1,6,8,0,0,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(523,p 0x3ae9cb50e5a4baeaa678c41862083102),(43,p 0x3ae9cb50e5a4aaa99e78c41852082902),(339,p 0x3ac96b50b5a4aa679a58841842082102),(113,p 0x1d64b5a899e79a58841842082102),(467,p 0x74b5ac99e7962108)] ?_
  decide +kernel

theorem step3076 : Forces 15 137 10 [1,6,8,0,0,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x3a731674e524baeaa678c41862083102),(209,p 0x3a731674e524baa9a678c41852082902),(833,p 0x3a73165cb524aa689e58a41842082102)] ?_
  decide +kernel

theorem step3077 : Forces 15 137 10 [1,6,8,0,0,0,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1669 : Forces 15 137 9 [1,6,8,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3070⟩, step3071⟩, step3072⟩, step3073⟩, step3074⟩, True.intro⟩, step3075⟩, step3076⟩, step3077⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
