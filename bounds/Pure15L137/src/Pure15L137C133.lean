import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5274 : Forces 15 137 11 [1,3,0,0,8,0,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step11968 : Forces 15 137 12 [1,3,10,0,8,0,6,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step11969 : Forces 15 137 12 [1,3,10,11,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step11970 : Forces 15 137 12 [1,3,10,0,8,11,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0xebae9ca4972d0714830941488e41872083902),(540,p 0xeae529444841c2108),(270,p 0x3ab94a5084202108),(1081,p 0x195ca5284210)] ?_
  decide +kernel

theorem step11971 : Forces 15 137 12 [1,3,10,0,8,0,6,11,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48a520528e4c831468a41852082902),(1,p 0x195ca528318c)] ?_
  decide +kernel

theorem step22087 : Forces 15 137 13 [1,3,10,0,8,0,6,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22088 : Forces 15 137 13 [1,3,10,12,8,0,6,0,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step22089 : Forces 15 137 13 [1,3,10,0,8,12,6,0,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step39204 : Forces 15 137 16 [1,3,10,0,8,0,6,12,9,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39205 : Forces 15 137 16 [1,3,10,15,8,0,6,12,9,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a099062873103186),(2,p 0x1d74b5a85ad24473143188),(2,p 0x1d2d6b1e318a)] ?_
  decide +kernel

theorem step39206 : Forces 15 137 16 [1,3,10,0,8,15,6,12,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step40996 : Forces 15 137 17 [1,3,10,0,8,0,6,12,9,11,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step40997 : Forces 15 137 17 [1,3,10,16,8,0,6,12,9,11,15,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step42205 : Forces 15 137 18 [1,3,10,0,8,16,6,12,9,11,15,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42206 : Forces 15 137 18 [1,3,10,17,8,16,6,12,9,11,15,0,5,2] [] Required := by
  refine collision 2 5 8 11 35 ?_
  decide +kernel

theorem step42207 : Forces 15 137 18 [1,3,10,0,8,16,6,12,9,11,15,17,5,2] [] Required := by
  refine collision 4 6 11 14 24 ?_
  decide +kernel

theorem step40998 : Forces 15 137 17 [1,3,10,0,8,16,6,12,9,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step42205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40999 : Forces 15 137 17 [1,3,10,0,8,0,6,12,9,11,15,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step39207 : Forces 15 137 16 [1,3,10,0,8,0,6,12,9,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step40996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40997⟩, True.intro⟩, step40998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39208 : Forces 15 137 16 [1,3,10,0,8,0,6,12,9,11,0,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step36550 : Forces 15 137 15 [1,3,10,0,8,0,6,12,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step39204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39205⟩, True.intro⟩, step39206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39207⟩, step39208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31154 : Forces 15 137 14 [1,3,10,0,8,0,6,12,9,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36550
  decide +kernel

theorem step22090 : Forces 15 137 13 [1,3,10,0,8,0,6,12,9,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31154
  decide +kernel

theorem step39209 : Forces 15 137 16 [1,3,10,0,8,0,6,0,9,11,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39210 : Forces 15 137 16 [1,3,10,15,8,0,6,0,9,11,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step39211 : Forces 15 137 16 [1,3,10,0,8,15,6,0,9,11,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step41000 : Forces 15 137 17 [1,3,10,0,8,0,6,15,9,11,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41001 : Forces 15 137 17 [1,3,10,16,8,0,6,15,9,11,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step41002 : Forces 15 137 17 [1,3,10,0,8,16,6,15,9,11,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step41003 : Forces 15 137 17 [1,3,10,0,8,0,6,15,9,11,12,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39212 : Forces 15 137 16 [1,3,10,0,8,0,6,15,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step41000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41001⟩, True.intro⟩, step41002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39213 : Forces 15 137 16 [1,3,10,0,8,0,6,0,9,11,12,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step36551 : Forces 15 137 15 [1,3,10,0,8,0,6,0,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step39209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39210⟩, True.intro⟩, step39211⟩, True.intro⟩, step39212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31155 : Forces 15 137 14 [1,3,10,0,8,0,6,0,9,11,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36551
  decide +kernel

theorem step22091 : Forces 15 137 13 [1,3,10,0,8,0,6,0,9,11,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31155
  decide +kernel

theorem step22092 : Forces 15 137 13 [1,3,10,0,8,0,6,0,9,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step11972 : Forces 15 137 12 [1,3,10,0,8,0,6,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22088⟩, True.intro⟩, step22089⟩, True.intro⟩, step22090⟩, True.intro⟩, True.intro⟩, step22091⟩, step22092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22093 : Forces 15 137 13 [1,3,10,0,8,0,6,0,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22094 : Forces 15 137 13 [1,3,10,12,8,0,6,0,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39214 : Forces 15 137 16 [1,3,10,0,8,12,6,0,9,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39215 : Forces 15 137 16 [1,3,10,15,8,12,6,0,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41004 : Forces 15 137 17 [1,3,10,0,8,12,6,15,9,0,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41005 : Forces 15 137 17 [1,3,10,16,8,12,6,15,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step42208 : Forces 15 137 18 [1,3,10,0,8,12,6,15,9,16,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42209 : Forces 15 137 18 [1,3,10,17,8,12,6,15,9,16,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 27 ?_
  decide +kernel

theorem step42210 : Forces 15 137 18 [1,3,10,0,8,12,6,15,9,16,11,17,5,2] [] Required := by
  refine collision 7 9 11 14 24 ?_
  decide +kernel

theorem step41006 : Forces 15 137 17 [1,3,10,0,8,12,6,15,9,16,11,0,5,2] [] Required := by
  refine splitGap ?_ step42208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41007 : Forces 15 137 17 [1,3,10,0,8,12,6,15,9,0,11,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39216 : Forces 15 137 16 [1,3,10,0,8,12,6,15,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step41004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41006⟩, True.intro⟩, step41007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39217 : Forces 15 137 16 [1,3,10,0,8,12,6,0,9,15,11,0,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step39218 : Forces 15 137 16 [1,3,10,0,8,12,6,0,9,0,11,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36552 : Forces 15 137 15 [1,3,10,0,8,12,6,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39216⟩, True.intro⟩, step39217⟩, True.intro⟩, step39218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31156 : Forces 15 137 14 [1,3,10,0,8,12,6,0,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36552
  decide +kernel

theorem step22095 : Forces 15 137 13 [1,3,10,0,8,12,6,0,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31156
  decide +kernel

theorem step39219 : Forces 15 137 16 [1,3,10,0,8,0,6,12,9,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step39220 : Forces 15 137 16 [1,3,10,15,8,0,6,12,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step39221 : Forces 15 137 16 [1,3,10,0,8,15,6,12,9,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step41008 : Forces 15 137 17 [1,3,10,0,8,0,6,12,9,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41009 : Forces 15 137 17 [1,3,10,16,8,0,6,12,9,15,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step41010 : Forces 15 137 17 [1,3,10,0,8,16,6,12,9,15,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step41011 : Forces 15 137 17 [1,3,10,0,8,0,6,12,9,15,11,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step39222 : Forces 15 137 16 [1,3,10,0,8,0,6,12,9,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step41008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41009⟩, True.intro⟩, step41010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39223 : Forces 15 137 16 [1,3,10,0,8,0,6,12,9,0,11,15,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x5cb524529044731458a41842082102),(1666,p 0xa528318c)] ?_
  decide +kernel

theorem step36553 : Forces 15 137 15 [1,3,10,0,8,0,6,12,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39220⟩, True.intro⟩, step39221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39222⟩, True.intro⟩, step39223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31157 : Forces 15 137 14 [1,3,10,0,8,0,6,12,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36553
  decide +kernel

theorem step22096 : Forces 15 137 13 [1,3,10,0,8,0,6,12,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31157
  decide +kernel

theorem step39224 : Forces 15 137 16 [1,3,10,0,8,0,6,0,9,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39225 : Forces 15 137 16 [1,3,10,15,8,0,6,0,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step39226 : Forces 15 137 16 [1,3,10,0,8,15,6,0,9,12,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step39227 : Forces 15 137 16 [1,3,10,0,8,0,6,15,9,12,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step41012 : Forces 15 137 17 [1,3,10,0,8,0,6,0,9,12,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step41013 : Forces 15 137 17 [1,3,10,16,8,0,6,0,9,12,11,15,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step41014 : Forces 15 137 17 [1,3,10,0,8,16,6,0,9,12,11,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step41015 : Forces 15 137 17 [1,3,10,0,8,0,6,16,9,12,11,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step39228 : Forces 15 137 16 [1,3,10,0,8,0,6,0,9,12,11,15,5,2] [] Required := by
  refine splitGap ?_ step41012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41013⟩, True.intro⟩, step41014⟩, True.intro⟩, step41015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36554 : Forces 15 137 15 [1,3,10,0,8,0,6,0,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step39224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39225⟩, True.intro⟩, step39226⟩, True.intro⟩, step39227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31158 : Forces 15 137 14 [1,3,10,0,8,0,6,0,9,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36554
  decide +kernel

theorem step22097 : Forces 15 137 13 [1,3,10,0,8,0,6,0,9,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31158
  decide +kernel

theorem step22098 : Forces 15 137 13 [1,3,10,0,8,0,6,0,9,0,11,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step11973 : Forces 15 137 12 [1,3,10,0,8,0,6,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22094⟩, True.intro⟩, step22095⟩, True.intro⟩, step22096⟩, True.intro⟩, step22097⟩, True.intro⟩, step22098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11974 : Forces 15 137 12 [1,3,10,0,8,0,6,0,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1084063182108)] ?_
  decide +kernel

theorem step5275 : Forces 15 137 11 [1,3,10,0,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11969⟩, True.intro⟩, step11970⟩, True.intro⟩, step11971⟩, True.intro⟩, step11972⟩, step11973⟩, step11974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5276 : Forces 15 137 11 [1,3,0,10,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d75d2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step5277 : Forces 15 137 11 [1,3,0,0,8,10,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d75d39492e5a0e29061282913c718838c2),(238,p 0xebab94a493250710830b1c318818c2),(715,p 0x7595ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step11975 : Forces 15 137 12 [1,3,0,0,8,0,6,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step11976 : Forces 15 137 12 [1,3,11,0,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xebae96a48b520528e4c831468a41852082902),(930,p 0xebac96a48a520528e4c831458a41852082902),(465,p 0x3abaa52923c63142108),(232,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11977 : Forces 15 137 12 [1,3,0,11,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step11978 : Forces 15 137 12 [1,3,0,0,8,11,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step11979 : Forces 15 137 12 [1,3,0,0,8,0,6,10,9,11,0,0,5,2] [] Required := by
  refine priced 10002 [(163,p 0xeba72d4316916b40b59ca92628f2c518828c2),(487,p 0x75d396a18b48b5a0992628f2c518828c2),(326,p 0x3ae98b50b5a4990628d2c518828c2),(162,p 0x74b5ac78c628b1c318818c2),(244,p 0x1d2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step11980 : Forces 15 137 12 [1,3,0,0,8,0,6,10,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step11981 : Forces 15 137 12 [1,3,0,0,8,0,6,10,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step5278 : Forces 15 137 11 [1,3,0,0,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11976⟩, step11977⟩, True.intro⟩, step11978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11979⟩, step11980⟩, step11981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11982 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22099 : Forces 15 137 13 [1,3,11,0,8,0,6,0,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22100 : Forces 15 137 13 [1,3,11,12,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22101 : Forces 15 137 13 [1,3,11,0,8,12,6,0,9,10,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step31159 : Forces 15 137 14 [1,3,11,0,8,0,6,12,9,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step31160 : Forces 15 137 14 [1,3,11,13,8,0,6,12,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step31161 : Forces 15 137 14 [1,3,11,0,8,13,6,12,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step31162 : Forces 15 137 14 [1,3,11,0,8,0,6,12,9,10,13,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31163 : Forces 15 137 14 [1,3,11,0,8,0,6,12,9,10,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step22102 : Forces 15 137 13 [1,3,11,0,8,0,6,12,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step31159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31160⟩, True.intro⟩, step31161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31162⟩, step31163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22103 : Forces 15 137 13 [1,3,11,0,8,0,6,0,9,10,12,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22104 : Forces 15 137 13 [1,3,11,0,8,0,6,0,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11983 : Forces 15 137 12 [1,3,11,0,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22100⟩, True.intro⟩, step22101⟩, True.intro⟩, step22102⟩, True.intro⟩, True.intro⟩, step22103⟩, step22104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11984 : Forces 15 137 12 [1,3,0,11,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step11985 : Forces 15 137 12 [1,3,0,0,8,11,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step22105 : Forces 15 137 13 [1,3,0,0,8,0,6,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step22106 : Forces 15 137 13 [1,3,12,0,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x3ae9ab50b5a45ad04c831468a41852082902),(1,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step22107 : Forces 15 137 13 [1,3,0,12,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step22108 : Forces 15 137 13 [1,3,0,0,8,12,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step22109 : Forces 15 137 13 [1,3,0,0,8,0,6,11,9,10,12,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step22110 : Forces 15 137 13 [1,3,0,0,8,0,6,11,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11986 : Forces 15 137 12 [1,3,0,0,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22106⟩, step22107⟩, True.intro⟩, step22108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22109⟩, step22110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11987 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,10,11,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step22111 : Forces 15 137 13 [1,3,0,0,8,0,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22112 : Forces 15 137 13 [1,3,12,0,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22113 : Forces 15 137 13 [1,3,0,12,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22114 : Forces 15 137 13 [1,3,0,0,8,12,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step22115 : Forces 15 137 13 [1,3,0,0,8,0,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22116 : Forces 15 137 13 [1,3,0,0,8,0,6,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step11988 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step22111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22112⟩, step22113⟩, True.intro⟩, step22114⟩, True.intro⟩, step22115⟩, True.intro⟩, True.intro⟩, step22116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5279 : Forces 15 137 11 [1,3,0,0,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11983⟩, step11984⟩, True.intro⟩, step11985⟩, True.intro⟩, step11986⟩, True.intro⟩, True.intro⟩, step11987⟩, step11988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11989 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22117 : Forces 15 137 13 [1,3,11,0,8,0,6,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22118 : Forces 15 137 13 [1,3,11,12,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step31164 : Forces 15 137 14 [1,3,11,0,8,12,6,0,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31165 : Forces 15 137 14 [1,3,11,13,8,12,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41016 : Forces 15 137 17 [1,3,11,0,8,12,6,13,9,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41017 : Forces 15 137 17 [1,3,11,16,8,12,6,13,9,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41018 : Forces 15 137 17 [1,3,11,0,8,12,6,13,9,16,10,0,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step41019 : Forces 15 137 17 [1,3,11,0,8,12,6,13,9,0,10,16,5,2] [] Required := by
  refine collision 5 8 10 13 31 ?_
  decide +kernel

theorem step39229 : Forces 15 137 16 [1,3,11,0,8,12,6,13,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41018⟩, True.intro⟩, step41019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36555 : Forces 15 137 15 [1,3,11,0,8,12,6,13,9,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39229
  decide +kernel

theorem step31166 : Forces 15 137 14 [1,3,11,0,8,12,6,13,9,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36555
  decide +kernel

theorem step31167 : Forces 15 137 14 [1,3,11,0,8,12,6,0,9,13,10,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step31168 : Forces 15 137 14 [1,3,11,0,8,12,6,0,9,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step22119 : Forces 15 137 13 [1,3,11,0,8,12,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31166⟩, True.intro⟩, step31167⟩, True.intro⟩, step31168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31169 : Forces 15 137 14 [1,3,11,0,8,0,6,12,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step31170 : Forces 15 137 14 [1,3,11,13,8,0,6,12,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step31171 : Forces 15 137 14 [1,3,11,0,8,13,6,12,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step31172 : Forces 15 137 14 [1,3,11,0,8,0,6,12,9,13,10,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31173 : Forces 15 137 14 [1,3,11,0,8,0,6,12,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step22120 : Forces 15 137 13 [1,3,11,0,8,0,6,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31170⟩, True.intro⟩, step31171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31172⟩, True.intro⟩, step31173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31174 : Forces 15 137 14 [1,3,11,0,8,0,6,0,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step31175 : Forces 15 137 14 [1,3,11,13,8,0,6,0,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31176 : Forces 15 137 14 [1,3,11,0,8,13,6,0,9,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31177 : Forces 15 137 14 [1,3,11,0,8,0,6,13,9,12,10,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step31178 : Forces 15 137 14 [1,3,11,0,8,0,6,0,9,12,10,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step22121 : Forces 15 137 13 [1,3,11,0,8,0,6,0,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step31174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31175⟩, True.intro⟩, step31176⟩, True.intro⟩, step31177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22122 : Forces 15 137 13 [1,3,11,0,8,0,6,0,9,0,10,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step11990 : Forces 15 137 12 [1,3,11,0,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22118⟩, True.intro⟩, step22119⟩, True.intro⟩, step22120⟩, True.intro⟩, step22121⟩, True.intro⟩, step22122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11991 : Forces 15 137 12 [1,3,0,11,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22123 : Forces 15 137 13 [1,3,0,0,8,11,6,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step31179 : Forces 15 137 14 [1,3,12,0,8,11,6,0,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31180 : Forces 15 137 14 [1,3,12,13,8,11,6,0,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step31181 : Forces 15 137 14 [1,3,12,0,8,11,6,13,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31182 : Forces 15 137 14 [1,3,12,0,8,11,6,0,9,13,10,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step31183 : Forces 15 137 14 [1,3,12,0,8,11,6,0,9,0,10,13,5,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step22124 : Forces 15 137 13 [1,3,12,0,8,11,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31181⟩, True.intro⟩, step31182⟩, True.intro⟩, step31183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22125 : Forces 15 137 13 [1,3,0,12,8,11,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step22126 : Forces 15 137 13 [1,3,0,0,8,11,6,12,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x1d398b3a62922d4814a38f34518828c2),(208,p 0x1d398b365a922d4814a38f34518828c2),(417,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22127 : Forces 15 137 13 [1,3,0,0,8,11,6,0,9,12,10,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892e520e290612828f34618830c2),(370,p 0xe63099083891c318818c2)] ?_
  decide +kernel

theorem step22128 : Forces 15 137 13 [1,3,0,0,8,11,6,0,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step11992 : Forces 15 137 12 [1,3,0,0,8,11,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22124⟩, step22125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22126⟩, True.intro⟩, step22127⟩, True.intro⟩, step22128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22129 : Forces 15 137 13 [1,3,0,0,8,0,6,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step31184 : Forces 15 137 14 [1,3,12,0,8,0,6,11,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step31185 : Forces 15 137 14 [1,3,12,13,8,0,6,11,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step31186 : Forces 15 137 14 [1,3,12,0,8,13,6,11,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(870,p 0xe9cc59d2d4916a40a51c78a41852082902),(87,p 0x74e62cc96a48a52068a41852082902),(260,p 0x3a73165ca5242908)] ?_
  decide +kernel

theorem step31187 : Forces 15 137 14 [1,3,12,0,8,0,6,11,9,13,10,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31188 : Forces 15 137 14 [1,3,12,0,8,0,6,11,9,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step22130 : Forces 15 137 13 [1,3,12,0,8,0,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31185⟩, True.intro⟩, step31186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31187⟩, True.intro⟩, step31188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22131 : Forces 15 137 13 [1,3,0,12,8,0,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step22132 : Forces 15 137 13 [1,3,0,0,8,12,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step22133 : Forces 15 137 13 [1,3,0,0,8,0,6,11,9,12,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step22134 : Forces 15 137 13 [1,3,0,0,8,0,6,11,9,0,10,12,5,2] [] Required := by
  refine collision 6 8 11 13 17 ?_
  decide +kernel

theorem step11993 : Forces 15 137 12 [1,3,0,0,8,0,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22130⟩, step22131⟩, True.intro⟩, step22132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22133⟩, True.intro⟩, step22134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11994 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,11,10,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step11995 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,0,10,11,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5280 : Forces 15 137 11 [1,3,0,0,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11990⟩, step11991⟩, True.intro⟩, step11992⟩, True.intro⟩, step11993⟩, True.intro⟩, step11994⟩, True.intro⟩, step11995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11996 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step11997 : Forces 15 137 12 [1,3,11,0,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step11998 : Forces 15 137 12 [1,3,0,11,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine priced 10003 [(526,p 0x75d31492e520e4c8314398834518828c2),(527,p 0x75b2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step11999 : Forces 15 137 12 [1,3,0,0,8,11,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step12000 : Forces 15 137 12 [1,3,0,0,8,0,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step22135 : Forces 15 137 13 [1,3,0,0,8,0,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22136 : Forces 15 137 13 [1,3,12,0,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22137 : Forces 15 137 13 [1,3,0,12,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step22138 : Forces 15 137 13 [1,3,0,0,8,12,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22139 : Forces 15 137 13 [1,3,0,0,8,0,6,12,9,11,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step22140 : Forces 15 137 13 [1,3,0,0,8,0,6,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12001 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step22135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22136⟩, step22137⟩, True.intro⟩, step22138⟩, True.intro⟩, step22139⟩, True.intro⟩, True.intro⟩, step22140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12002 : Forces 15 137 12 [1,3,0,0,8,0,6,0,9,0,11,10,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5281 : Forces 15 137 11 [1,3,0,0,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step11996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11997⟩, step11998⟩, True.intro⟩, step11999⟩, True.intro⟩, step12000⟩, True.intro⟩, step12001⟩, step12002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2387 : Forces 15 137 10 [1,3,0,0,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5275⟩, step5276⟩, True.intro⟩, step5277⟩, True.intro⟩, step5278⟩, True.intro⟩, step5279⟩, step5280⟩, step5281⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
