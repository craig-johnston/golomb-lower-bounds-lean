import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4029 : Forces 15 137 11 [1,3,0,0,9,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8985 : Forces 15 137 12 [1,3,10,0,9,0,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8986 : Forces 15 137 12 [1,3,10,11,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8987 : Forces 15 137 12 [1,3,10,0,9,11,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 40 [(2,p 0xebae9ca4972d0714830941478e41872083902),(1,p 0x75d5cb524992838841858841842082102),(3,p 0x3abaa52924c841c2108),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step8988 : Forces 15 137 12 [1,3,10,0,9,0,7,11,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(1071,p 0xebac96a48a520528e4c831468a41852082902),(358,p 0x3abaa52923c63142108),(357,p 0x65754a524318c),(1071,p 0xcae5294)] ?_
  decide +kernel

theorem step17874 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17875 : Forces 15 137 13 [1,3,10,12,9,0,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17876 : Forces 15 137 13 [1,3,10,0,9,12,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17877 : Forces 15 137 13 [1,3,10,0,9,0,7,12,5,11,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17878 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,11,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17879 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,11,0,12,6,2] [] Required := by
  refine priced 10001 [(220,p 0x3a72d439692e520e4c831478a41852082902),(659,p 0x3a62d42d692a520e44731458a41852082902),(330,p 0xb5ac99083873182108),(1868,p 0x2d6b1084073182108),(330,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step8989 : Forces 15 137 12 [1,3,10,0,9,0,7,0,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step17874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17875⟩, True.intro⟩, step17876⟩, True.intro⟩, step17877⟩, True.intro⟩, True.intro⟩, step17878⟩, step17879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17880 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17881 : Forces 15 137 13 [1,3,10,12,9,0,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step38538 : Forces 15 137 16 [1,3,10,0,9,12,7,0,5,0,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step38539 : Forces 15 137 16 [1,3,10,15,9,12,7,0,5,0,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step40454 : Forces 15 137 17 [1,3,10,0,9,12,7,15,5,0,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40455 : Forces 15 137 17 [1,3,10,16,9,12,7,15,5,0,11,0,6,2] [] Required := by
  refine collision 0 5 5 9 39 ?_
  decide +kernel

theorem step40456 : Forces 15 137 17 [1,3,10,0,9,12,7,15,5,16,11,0,6,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step40457 : Forces 15 137 17 [1,3,10,0,9,12,7,15,5,0,11,16,6,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step38540 : Forces 15 137 16 [1,3,10,0,9,12,7,15,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step40454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40456⟩, True.intro⟩, step40457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38541 : Forces 15 137 16 [1,3,10,0,9,12,7,0,5,15,11,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x3a7316398a1cc4972d0714830941478c41862083102),(555,p 0x3a731654941c58841842082102)] ?_
  decide +kernel

theorem step38542 : Forces 15 137 16 [1,3,10,0,9,12,7,0,5,0,11,15,6,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step35424 : Forces 15 137 15 [1,3,10,0,9,12,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step38538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38540⟩, True.intro⟩, step38541⟩, True.intro⟩, step38542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28781 : Forces 15 137 14 [1,3,10,0,9,12,7,0,5,0,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step35424
  decide +kernel

theorem step17882 : Forces 15 137 13 [1,3,10,0,9,12,7,0,5,0,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step28781
  decide +kernel

theorem step17883 : Forces 15 137 13 [1,3,10,0,9,0,7,12,5,0,11,0,6,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c931468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step17884 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,12,11,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17885 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,0,11,12,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8990 : Forces 15 137 12 [1,3,10,0,9,0,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step17880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17881⟩, True.intro⟩, step17882⟩, True.intro⟩, step17883⟩, True.intro⟩, step17884⟩, True.intro⟩, step17885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17886 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c831478c41852082902),(2,p 0x7572d492a4a0e44731468841842082102),(2,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step17887 : Forces 15 137 13 [1,3,10,12,9,0,7,0,5,0,0,11,6,2] [] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c99062873103186),(2,p 0x7572d492a4a0e4473143188),(2,p 0x2ea94a49321071e318a)] ?_
  decide +kernel

theorem step17888 : Forces 15 137 13 [1,3,10,0,9,12,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17889 : Forces 15 137 13 [1,3,10,0,9,0,7,12,5,0,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17890 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,12,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step17891 : Forces 15 137 13 [1,3,10,0,9,0,7,0,5,0,12,11,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8991 : Forces 15 137 12 [1,3,10,0,9,0,7,0,5,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step17886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17887⟩, True.intro⟩, step17888⟩, True.intro⟩, step17889⟩, True.intro⟩, step17890⟩, step17891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4030 : Forces 15 137 11 [1,3,10,0,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8986⟩, True.intro⟩, step8987⟩, True.intro⟩, step8988⟩, True.intro⟩, step8989⟩, step8990⟩, step8991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4031 : Forces 15 137 11 [1,3,0,10,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d75931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8992 : Forces 15 137 12 [1,3,0,0,9,10,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step8993 : Forces 15 137 12 [1,3,11,0,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 40 [(2,p 0xebae9ca4972d0714830941478e41872083902),(1,p 0x75d5cb524992838841858841842082102),(3,p 0x3abaa52924c841c2108),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step8994 : Forces 15 137 12 [1,3,0,11,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step8995 : Forces 15 137 12 [1,3,0,0,9,10,7,11,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step8996 : Forces 15 137 12 [1,3,0,0,9,10,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 10004 [(155,p 0xeba72d439692e5a0e29061282913c718838c2),(388,p 0xeba72d439692e5a0e290612828f34618830c2),(155,p 0xeba72d439692e520e290612828f34618830c2),(310,p 0x74b5ac99083891c318818c2),(77,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step17892 : Forces 15 137 13 [1,3,0,0,9,10,7,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step17893 : Forces 15 137 13 [1,3,12,0,9,10,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 9999 [(448,p 0x74e62ce9ca4972d0714830941478e41862083102),(45,p 0x74e62cc96a497290712830941478a41852082902),(628,p 0x3a73165cb524992838841858841842082102),(135,p 0x1d318b2e52924c941c2108)] ?_
  decide +kernel

theorem step17894 : Forces 15 137 13 [1,3,0,12,9,10,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x74e62ce9ca4972d071483094144a083c718838c2)] ?_
  decide +kernel

theorem step17895 : Forces 15 137 13 [1,3,0,0,9,10,7,12,5,0,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step17896 : Forces 15 137 13 [1,3,0,0,9,10,7,0,5,12,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step17897 : Forces 15 137 13 [1,3,0,0,9,10,7,0,5,0,11,12,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1d39492e5a0e29061282913c618830c2),(351,p 0x1d39492e520e250612828f3c618830c2),(176,p 0xb96a493250710830d24418820c2),(702,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step8997 : Forces 15 137 12 [1,3,0,0,9,10,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step17892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17893⟩, step17894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17895⟩, True.intro⟩, step17896⟩, True.intro⟩, step17897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8998 : Forces 15 137 12 [1,3,0,0,9,10,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step4032 : Forces 15 137 11 [1,3,0,0,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8993⟩, step8994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step8995⟩, True.intro⟩, step8996⟩, step8997⟩, step8998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4033 : Forces 15 137 11 [1,3,0,0,9,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1d75b314916a40a51c992628f2c518828c2),(455,p 0x75954a52468c628b1c318818c2)] ?_
  decide +kernel

theorem step8999 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9000 : Forces 15 137 12 [1,3,11,0,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step9001 : Forces 15 137 12 [1,3,0,11,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step9002 : Forces 15 137 12 [1,3,0,0,9,11,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 10004 [(155,p 0xeba72d439692e5a0e29061282913c718838c2),(388,p 0xeba72d439692e5a0e290612828f34618830c2),(155,p 0xeba72d439692e520e290612828f34618830c2),(310,p 0x74b5ac99083891c318818c2),(77,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step9003 : Forces 15 137 12 [1,3,0,0,9,0,7,11,5,10,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xeba72d4396918b40b59ca92629134618830c2),(1,p 0x1d2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step9004 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,10,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step17898 : Forces 15 137 13 [1,3,0,0,9,0,7,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17899 : Forces 15 137 13 [1,3,12,0,9,0,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step17900 : Forces 15 137 13 [1,3,0,12,9,0,7,0,5,10,0,11,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step17901 : Forces 15 137 13 [1,3,0,0,9,12,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17902 : Forces 15 137 13 [1,3,0,0,9,0,7,12,5,10,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17903 : Forces 15 137 13 [1,3,0,0,9,0,7,0,5,10,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9005 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step17898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17899⟩, step17900⟩, True.intro⟩, step17901⟩, True.intro⟩, step17902⟩, True.intro⟩, True.intro⟩, step17903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4034 : Forces 15 137 11 [1,3,0,0,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9000⟩, step9001⟩, True.intro⟩, step9002⟩, True.intro⟩, step9003⟩, True.intro⟩, True.intro⟩, step9004⟩, step9005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9006 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17904 : Forces 15 137 13 [1,3,11,0,9,0,7,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17905 : Forces 15 137 13 [1,3,11,12,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28782 : Forces 15 137 14 [1,3,11,0,9,12,7,0,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28783 : Forces 15 137 14 [1,3,11,13,9,12,7,0,5,0,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step28784 : Forces 15 137 14 [1,3,11,0,9,12,7,13,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(351,p 0x1d398b3a72922d4816a38a51878c41862083102),(877,p 0x74e62cb96a48a52058a41842082102),(176,p 0x731854a5242108)] ?_
  decide +kernel

theorem step28785 : Forces 15 137 14 [1,3,11,0,9,12,7,0,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step28786 : Forces 15 137 14 [1,3,11,0,9,12,7,0,5,0,10,13,6,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step17906 : Forces 15 137 13 [1,3,11,0,9,12,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step28782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28784⟩, True.intro⟩, step28785⟩, True.intro⟩, step28786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17907 : Forces 15 137 13 [1,3,11,0,9,0,7,12,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c931468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step17908 : Forces 15 137 13 [1,3,11,0,9,0,7,0,5,12,10,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17909 : Forces 15 137 13 [1,3,11,0,9,0,7,0,5,0,10,12,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step9007 : Forces 15 137 12 [1,3,11,0,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17905⟩, True.intro⟩, step17906⟩, True.intro⟩, step17907⟩, True.intro⟩, step17908⟩, True.intro⟩, step17909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9008 : Forces 15 137 12 [1,3,0,11,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17910 : Forces 15 137 13 [1,3,0,0,9,11,7,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step17911 : Forces 15 137 13 [1,3,12,0,9,11,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10004 [(303,p 0x74e62ce9ca4972d0714830941478e41862083102),(152,p 0x74e62ce9ca4972d0714830941478c41862083102),(151,p 0x3a73165cb524a92838941858841842082102),(606,p 0x3a73165cb524992838841858841842082102)] ?_
  decide +kernel

theorem step17912 : Forces 15 137 13 [1,3,0,12,9,11,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x74e62ce9ca4972d071483094144a083c718838c2)] ?_
  decide +kernel

theorem step17913 : Forces 15 137 13 [1,3,0,0,9,11,7,12,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step17914 : Forces 15 137 13 [1,3,0,0,9,11,7,0,5,12,10,0,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step17915 : Forces 15 137 13 [1,3,0,0,9,11,7,0,5,0,10,12,6,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step9009 : Forces 15 137 12 [1,3,0,0,9,11,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17911⟩, step17912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17913⟩, True.intro⟩, step17914⟩, True.intro⟩, step17915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9010 : Forces 15 137 12 [1,3,0,0,9,0,7,11,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(492,p 0xe9cc59d314916a40a51c992628f2c518828c2),(328,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(164,p 0x74e62cb96a48a52088e628b2c418820c2),(164,p 0x74e62cb96a48a52088e628b24418820c2),(163,p 0x3a6b1654a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step9011 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,11,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step9012 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,0,10,11,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4035 : Forces 15 137 11 [1,3,0,0,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step9006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9007⟩, step9008⟩, True.intro⟩, step9009⟩, True.intro⟩, step9010⟩, True.intro⟩, step9011⟩, True.intro⟩, step9012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9013 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17916 : Forces 15 137 13 [1,3,11,0,9,0,7,0,5,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c831478c41852082902),(2,p 0x7572d492a4a0e44731468841842082102),(2,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step17917 : Forces 15 137 13 [1,3,11,12,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c99062873103186),(2,p 0x7572d492a4a0e4473143188),(2,p 0x2ea94a49321071e318a)] ?_
  decide +kernel

theorem step17918 : Forces 15 137 13 [1,3,11,0,9,12,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step17919 : Forces 15 137 13 [1,3,11,0,9,0,7,12,5,0,0,10,6,2] [] Required := by
  refine priced 10000 [(769,p 0x3ac96a48a520528e3c731458a41852082102),(2308,p 0xcaa52923c63142908)] ?_
  decide +kernel

theorem step17920 : Forces 15 137 13 [1,3,11,0,9,0,7,0,5,12,0,10,6,2] [] Required := by
  refine priced 10001 [(220,p 0x3a72d439692e520e4c831478a41852082902),(659,p 0x3a62d42d692a520e44731458a41852082902),(330,p 0xb5ac99083873182108),(1868,p 0x2d6b1084073182108),(330,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step17921 : Forces 15 137 13 [1,3,11,0,9,0,7,0,5,0,12,10,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step9014 : Forces 15 137 12 [1,3,11,0,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step17916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17917⟩, True.intro⟩, step17918⟩, True.intro⟩, step17919⟩, True.intro⟩, step17920⟩, step17921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9015 : Forces 15 137 12 [1,3,0,11,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9016 : Forces 15 137 12 [1,3,0,0,9,11,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step9017 : Forces 15 137 12 [1,3,0,0,9,0,7,11,5,0,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step9018 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step9019 : Forces 15 137 12 [1,3,0,0,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4036 : Forces 15 137 11 [1,3,0,0,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step9013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9014⟩, step9015⟩, True.intro⟩, step9016⟩, True.intro⟩, step9017⟩, True.intro⟩, step9018⟩, step9019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2010 : Forces 15 137 10 [1,3,0,0,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step4029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4030⟩, step4031⟩, True.intro⟩, step4032⟩, True.intro⟩, step4033⟩, True.intro⟩, step4034⟩, step4035⟩, step4036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4037 : Forces 15 137 11 [1,3,0,0,0,9,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step4038 : Forces 15 137 11 [1,3,10,0,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1d75d39492e5a0e29062678e41872083902),(741,p 0x1d7572d492a4a0e21061e58841842082102),(370,p 0x3abaa529225081a2108)] ?_
  decide +kernel

theorem step9020 : Forces 15 137 12 [1,3,0,10,0,9,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9021 : Forces 15 137 12 [1,3,11,10,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(37,p 0xebae9ca4972d0716831524a41051872883942),(224,p 0xebae9ca49729071483111ca40e51872883942),(1061,p 0x1d7572d492a4a0e21061e3148),(168,p 0x3abaa52924c841c314a)] ?_
  decide +kernel

theorem step9022 : Forces 15 137 12 [1,3,0,10,11,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step9023 : Forces 15 137 12 [1,3,0,10,0,9,7,11,5,0,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step9024 : Forces 15 137 12 [1,3,0,10,0,9,7,0,5,11,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step9025 : Forces 15 137 12 [1,3,0,10,0,9,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 10002 [(66,p 0xe9cc59d39492e5a0e29062641483c718838c2),(197,p 0xe9cc59d39492e520e29062639483c618830c2),(132,p 0xe9cc59d39492e520e29062239482c518828c2),(131,p 0xe9cc5992d492a4a0e25061e39482c418820c2),(724,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step17922 : Forces 15 137 13 [1,3,0,10,0,9,7,0,5,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17923 : Forces 15 137 13 [1,3,12,10,0,9,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step17924 : Forces 15 137 13 [1,3,0,10,12,9,7,0,5,0,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d6cc524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step17925 : Forces 15 137 13 [1,3,0,10,0,9,7,12,5,0,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17926 : Forces 15 137 13 [1,3,0,10,0,9,7,0,5,12,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step17927 : Forces 15 137 13 [1,3,0,10,0,9,7,0,5,0,12,11,6,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e5a0e290626394834618830c2),(76,p 0x1d39492a520e25061e394834618830c2),(909,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9026 : Forces 15 137 12 [1,3,0,10,0,9,7,0,5,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step17922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17923⟩, True.intro⟩, step17924⟩, True.intro⟩, True.intro⟩, step17925⟩, True.intro⟩, step17926⟩, step17927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4039 : Forces 15 137 11 [1,3,0,10,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step9020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9021⟩, True.intro⟩, step9022⟩, True.intro⟩, True.intro⟩, step9023⟩, True.intro⟩, step9024⟩, step9025⟩, step9026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9027 : Forces 15 137 12 [1,3,0,0,10,9,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step9028 : Forces 15 137 12 [1,3,11,0,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 40 [(2,p 0xebae9ca4972d0714830941478e41872083902),(1,p 0x75d5cb524992838841858841842082102),(3,p 0x3abaa52924c841c2108),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step9029 : Forces 15 137 12 [1,3,0,11,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step9030 : Forces 15 137 12 [1,3,0,0,10,9,7,11,5,0,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step9031 : Forces 15 137 12 [1,3,0,0,10,9,7,0,5,11,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step9032 : Forces 15 137 12 [1,3,0,0,10,9,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 122 [(6,p 0xe9cc59d39492e5a0e290612828f3c618830c2),(5,p 0x74e62cb96a493250712830d24418820c2),(2,p 0x3a73165cb524992838b24318818c2),(2,p 0x3a631654a52499083891c318818c2)] ?_
  decide +kernel

theorem step9033 : Forces 15 137 12 [1,3,0,0,10,9,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step4040 : Forces 15 137 11 [1,3,0,0,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step9027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9028⟩, step9029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9030⟩, True.intro⟩, step9031⟩, step9032⟩, step9033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4041 : Forces 15 137 11 [1,3,0,0,0,9,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(14,p 0x1d75d394918a40b51c5a8c4d13c718838c2),(94,p 0x1d75d394918a40a51c528c4d13c718838c2),(89,p 0x1d75d394918a40a51c528c4d134618830c2),(71,p 0x1d75d394918a40a51c528c4cf34618830c2),(108,p 0x1d75d394916a40a51c528c4cf34618830c2),(56,p 0x1d75d354916a40a51c528c3cd34618830c2),(606,p 0x75d5cb52452903cd24418820c2),(56,p 0x3adae5a923491c318818c2),(230,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step4042 : Forces 15 137 11 [1,3,0,0,0,9,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 73 [(4,p 0x1d74e5a872d25cb41c520c4cf3c618830c2),(2,p 0x1d74c5a85ad254a41c4a0c3cd24418820c2),(2,p 0x74b5ac4a102c91c318818c2),(1,p 0x74b5ac42102c91c318818c2),(2,p 0xc6302108)] ?_
  decide +kernel

theorem step4043 : Forces 15 137 11 [1,3,0,0,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1d398b3a72925cb41c520c4cf34618830c2),(416,p 0x1d398b2e5a9254941c420c3cd24418820c2),(417,p 0x1d398b2e5a924c941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step4044 : Forces 15 137 11 [1,3,0,0,0,9,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step2011 : Forces 15 137 10 [1,3,0,0,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step4037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4038⟩, step4039⟩, step4040⟩, True.intro⟩, True.intro⟩, step4041⟩, True.intro⟩, step4042⟩, step4043⟩, step4044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2012 : Forces 15 137 10 [1,3,0,0,0,0,7,9,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x3aeba7292314816a3954cf2c518828c2),(434,p 0x3aeb25a922d4814a39344f2c518828c2),(52,p 0x3aeb25a922d4814a39344d2c518828c2),(139,p 0x3aeae5a92294814a3933cd24418820c2),(18,p 0x1d7572d4914a4113cd24418820c2),(191,p 0x1d7572d4914a4113cb24418820c2),(312,p 0xeb2a94a48f34b24318818c2),(139,p 0xeb2a94a48f34b1c318818c2)] ?_
  decide +kernel

end Pure15L137
