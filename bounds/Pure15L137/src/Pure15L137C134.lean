import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5282 : Forces 15 137 11 [1,3,0,0,8,0,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12003 : Forces 15 137 12 [1,3,10,0,8,0,6,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step12004 : Forces 15 137 12 [1,3,10,11,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step12005 : Forces 15 137 12 [1,3,10,0,8,11,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0xeba72d47572d0714830a41488e41872083902),(334,p 0xeba72d45d5290712830841478a41852082902),(1000,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step12006 : Forces 15 137 12 [1,3,10,0,8,0,6,11,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xeba72d45ca4a0524e4c831468a41852082902),(555,p 0xeba62d45ca4a0524e4c831468a41852082902),(1111,p 0xc96b5894a4318c)] ?_
  decide +kernel

theorem step22141 : Forces 15 137 13 [1,3,10,0,8,0,6,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22142 : Forces 15 137 13 [1,3,10,12,8,0,6,0,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step22143 : Forces 15 137 13 [1,3,10,0,8,12,6,0,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step39230 : Forces 15 137 16 [1,3,10,0,8,0,6,12,11,9,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39231 : Forces 15 137 16 [1,3,10,15,8,0,6,12,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39232 : Forces 15 137 16 [1,3,10,0,8,15,6,12,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39233 : Forces 15 137 16 [1,3,10,0,8,0,6,12,11,9,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step39234 : Forces 15 137 16 [1,3,10,0,8,0,6,12,11,9,0,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step36556 : Forces 15 137 15 [1,3,10,0,8,0,6,12,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step39230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39231⟩, True.intro⟩, step39232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39233⟩, step39234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31189 : Forces 15 137 14 [1,3,10,0,8,0,6,12,11,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36556
  decide +kernel

theorem step22144 : Forces 15 137 13 [1,3,10,0,8,0,6,12,11,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31189
  decide +kernel

theorem step22145 : Forces 15 137 13 [1,3,10,0,8,0,6,0,11,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22146 : Forces 15 137 13 [1,3,10,0,8,0,6,0,11,9,0,12,5,2] [] Required := by
  refine priced 10003 [(488,p 0x3a72d431692a520e44831468a41852082902),(488,p 0x3a6ad42d692a520e44731468a41852082902),(244,p 0x2d6b26420e3c63142108),(975,p 0x2d6b22420e3c63142108)] ?_
  decide +kernel

theorem step12007 : Forces 15 137 12 [1,3,10,0,8,0,6,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22142⟩, True.intro⟩, step22143⟩, True.intro⟩, step22144⟩, True.intro⟩, True.intro⟩, step22145⟩, step22146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22147 : Forces 15 137 13 [1,3,10,0,8,0,6,0,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628cae520e4c831478c41852082902),(2,p 0x74e62cbaa4a0e44731468841842082102),(2,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step22148 : Forces 15 137 13 [1,3,10,12,8,0,6,0,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step22149 : Forces 15 137 13 [1,3,10,0,8,12,6,0,0,9,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step22150 : Forces 15 137 13 [1,3,10,0,8,0,6,12,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145ca4a0524e44831468a41852082902),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step22151 : Forces 15 137 13 [1,3,10,0,8,0,6,0,12,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22152 : Forces 15 137 13 [1,3,10,0,8,0,6,0,0,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e4c831478c41852082902),(2,p 0xbaa4a0e44731468841842082102),(2,p 0xaa6420e3c63142108)] ?_
  decide +kernel

theorem step12008 : Forces 15 137 12 [1,3,10,0,8,0,6,0,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step22147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22148⟩, True.intro⟩, step22149⟩, True.intro⟩, step22150⟩, step22151⟩, True.intro⟩, True.intro⟩, step22152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12009 : Forces 15 137 12 [1,3,10,0,8,0,6,0,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac99084063182108)] ?_
  decide +kernel

theorem step5283 : Forces 15 137 11 [1,3,10,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12004⟩, True.intro⟩, step12005⟩, True.intro⟩, step12006⟩, step12007⟩, True.intro⟩, step12008⟩, step12009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5284 : Forces 15 137 11 [1,3,0,10,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step5285 : Forces 15 137 11 [1,3,0,0,8,10,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8eae5a0e29061482913c718838c2),(1,p 0x1d74e5a8baa520e250610828f2c518828c2),(3,p 0x7592d6a2a990838b1c318818c2)] ?_
  decide +kernel

theorem step5286 : Forces 15 137 11 [1,3,0,0,8,0,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step12010 : Forces 15 137 12 [1,3,0,0,8,0,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22153 : Forces 15 137 13 [1,3,11,0,8,0,6,0,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22154 : Forces 15 137 13 [1,3,11,12,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22155 : Forces 15 137 13 [1,3,11,0,8,12,6,0,10,9,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step31190 : Forces 15 137 14 [1,3,11,0,8,0,6,12,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step31191 : Forces 15 137 14 [1,3,11,13,8,0,6,12,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step31192 : Forces 15 137 14 [1,3,11,0,8,13,6,12,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step31193 : Forces 15 137 14 [1,3,11,0,8,0,6,12,10,9,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step31194 : Forces 15 137 14 [1,3,11,0,8,0,6,12,10,9,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step22156 : Forces 15 137 13 [1,3,11,0,8,0,6,12,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31191⟩, True.intro⟩, step31192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31193⟩, step31194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22157 : Forces 15 137 13 [1,3,11,0,8,0,6,0,10,9,12,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22158 : Forces 15 137 13 [1,3,11,0,8,0,6,0,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12011 : Forces 15 137 12 [1,3,11,0,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22154⟩, True.intro⟩, step22155⟩, True.intro⟩, step22156⟩, True.intro⟩, True.intro⟩, step22157⟩, step22158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12012 : Forces 15 137 12 [1,3,0,11,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step12013 : Forces 15 137 12 [1,3,0,0,8,11,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step22159 : Forces 15 137 13 [1,3,0,0,8,0,6,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step31195 : Forces 15 137 14 [1,3,12,0,8,0,6,11,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step31196 : Forces 15 137 14 [1,3,12,13,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step31197 : Forces 15 137 14 [1,3,12,0,8,13,6,11,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step31198 : Forces 15 137 14 [1,3,12,0,8,0,6,11,10,9,13,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31199 : Forces 15 137 14 [1,3,12,0,8,0,6,11,10,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step22160 : Forces 15 137 13 [1,3,12,0,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31196⟩, True.intro⟩, step31197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31198⟩, step31199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22161 : Forces 15 137 13 [1,3,0,12,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3ae9cb50c5a45ad04c8314398834518828c2),(172,p 0x1d74c5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step22162 : Forces 15 137 13 [1,3,0,0,8,12,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b40f34518828c2),(2,p 0x75d2d6a16b48d24418820c2),(2,p 0xe96b5891c318818c2)] ?_
  decide +kernel

theorem step22163 : Forces 15 137 13 [1,3,0,0,8,0,6,11,10,9,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step22164 : Forces 15 137 13 [1,3,0,0,8,0,6,11,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12014 : Forces 15 137 12 [1,3,0,0,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22160⟩, step22161⟩, True.intro⟩, step22162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22163⟩, step22164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12015 : Forces 15 137 12 [1,3,0,0,8,0,6,0,10,9,11,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step22165 : Forces 15 137 13 [1,3,0,0,8,0,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22166 : Forces 15 137 13 [1,3,12,0,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22167 : Forces 15 137 13 [1,3,0,12,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22168 : Forces 15 137 13 [1,3,0,0,8,12,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step22169 : Forces 15 137 13 [1,3,0,0,8,0,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22170 : Forces 15 137 13 [1,3,0,0,8,0,6,0,10,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12016 : Forces 15 137 12 [1,3,0,0,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step22165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22166⟩, step22167⟩, True.intro⟩, step22168⟩, True.intro⟩, step22169⟩, True.intro⟩, True.intro⟩, step22170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5287 : Forces 15 137 11 [1,3,0,0,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12011⟩, step12012⟩, True.intro⟩, step12013⟩, True.intro⟩, step12014⟩, True.intro⟩, True.intro⟩, step12015⟩, step12016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5288 : Forces 15 137 11 [1,3,0,0,8,0,6,0,0,9,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step5289 : Forces 15 137 11 [1,3,0,0,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2388 : Forces 15 137 10 [1,3,0,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5283⟩, step5284⟩, True.intro⟩, step5285⟩, True.intro⟩, step5286⟩, step5287⟩, True.intro⟩, step5288⟩, step5289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5290 : Forces 15 137 11 [1,3,0,0,8,0,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12017 : Forces 15 137 12 [1,3,10,0,8,0,6,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step12018 : Forces 15 137 12 [1,3,10,11,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step12019 : Forces 15 137 12 [1,3,10,0,8,11,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(215,p 0xe9cc59d7572d0714830941488e41872083902),(538,p 0xe9cc59d5d5250712830841478a41852082902),(107,p 0xe9cc5995d5250712830841468a41852082902),(1828,p 0xc630aa64210)] ?_
  decide +kernel

theorem step12020 : Forces 15 137 12 [1,3,10,0,8,0,6,11,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(465,p 0xe9cc59d5cb4a0524e4c831478a41852082902),(233,p 0xe9cc59b5cb4a0524e4c831468a41852082902),(232,p 0xe9cc5995ca4a0524e4c831468a41852082902),(233,p 0xe9cc5975494a04a4e44731458841842082102),(930,p 0x63185494a4318c)] ?_
  decide +kernel

theorem step22171 : Forces 15 137 13 [1,3,10,0,8,0,6,0,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22172 : Forces 15 137 13 [1,3,10,12,8,0,6,0,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39235 : Forces 15 137 16 [1,3,10,0,8,12,6,0,11,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39236 : Forces 15 137 16 [1,3,10,15,8,12,6,0,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39237 : Forces 15 137 16 [1,3,10,0,8,12,6,15,11,0,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step39238 : Forces 15 137 16 [1,3,10,0,8,12,6,0,11,15,9,0,5,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step39239 : Forces 15 137 16 [1,3,10,0,8,12,6,0,11,0,9,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36557 : Forces 15 137 15 [1,3,10,0,8,12,6,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39237⟩, True.intro⟩, step39238⟩, True.intro⟩, step39239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31200 : Forces 15 137 14 [1,3,10,0,8,12,6,0,11,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36557
  decide +kernel

theorem step22173 : Forces 15 137 13 [1,3,10,0,8,12,6,0,11,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31200
  decide +kernel

theorem step39240 : Forces 15 137 16 [1,3,10,0,8,0,6,12,11,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step39241 : Forces 15 137 16 [1,3,10,15,8,0,6,12,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39242 : Forces 15 137 16 [1,3,10,0,8,15,6,12,11,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39243 : Forces 15 137 16 [1,3,10,0,8,0,6,12,11,15,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step39244 : Forces 15 137 16 [1,3,10,0,8,0,6,12,11,0,9,15,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step36558 : Forces 15 137 15 [1,3,10,0,8,0,6,12,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39241⟩, True.intro⟩, step39242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39243⟩, True.intro⟩, step39244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31201 : Forces 15 137 14 [1,3,10,0,8,0,6,12,11,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36558
  decide +kernel

theorem step22174 : Forces 15 137 13 [1,3,10,0,8,0,6,12,11,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31201
  decide +kernel

theorem step22175 : Forces 15 137 13 [1,3,10,0,8,0,6,0,11,12,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22176 : Forces 15 137 13 [1,3,10,0,8,0,6,0,11,0,9,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12021 : Forces 15 137 12 [1,3,10,0,8,0,6,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22172⟩, True.intro⟩, step22173⟩, True.intro⟩, step22174⟩, True.intro⟩, step22175⟩, True.intro⟩, step22176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22177 : Forces 15 137 13 [1,3,10,0,8,0,6,0,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628cae520e4c831478c41852082902),(2,p 0x74e62cbaa4a0e44731468841842082102),(2,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step22178 : Forces 15 137 13 [1,3,10,12,8,0,6,0,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step22179 : Forces 15 137 13 [1,3,10,0,8,12,6,0,0,11,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step22180 : Forces 15 137 13 [1,3,10,0,8,0,6,12,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step22181 : Forces 15 137 13 [1,3,10,0,8,0,6,0,12,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22182 : Forces 15 137 13 [1,3,10,0,8,0,6,0,0,11,9,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e4c831478c41852082902),(2,p 0xbaa4a0e44731468841842082102),(2,p 0xaa6420e3c63142108)] ?_
  decide +kernel

theorem step12022 : Forces 15 137 12 [1,3,10,0,8,0,6,0,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step22177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22178⟩, True.intro⟩, step22179⟩, True.intro⟩, step22180⟩, step22181⟩, True.intro⟩, True.intro⟩, step22182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12023 : Forces 15 137 12 [1,3,10,0,8,0,6,0,0,0,9,11,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x32ba64a0e44731458a41852082902),(1579,p 0x2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step5291 : Forces 15 137 11 [1,3,10,0,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12018⟩, True.intro⟩, step12019⟩, True.intro⟩, step12020⟩, step12021⟩, step12022⟩, True.intro⟩, step12023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5292 : Forces 15 137 11 [1,3,0,10,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b32ba64a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12024 : Forces 15 137 12 [1,3,0,0,8,10,6,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step12025 : Forces 15 137 12 [1,3,11,0,8,10,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(215,p 0xe9cc59d7572d0714830941488e41872083902),(538,p 0xe9cc59d5d5250712830841478a41852082902),(107,p 0xe9cc5995d5250712830841468a41852082902),(1828,p 0xc630aa64210)] ?_
  decide +kernel

theorem step12026 : Forces 15 137 12 [1,3,0,11,8,10,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x74e62cebab9483894184a0a34618830c2),(454,p 0x74e62ceb2b9483894184a0a34518828c2),(182,p 0x74e62ceb2a948389418420a2c518828c2),(182,p 0x74e62ccaea928388418420a2c518828c2),(182,p 0x1d318b2eaa6420e1c318818c2),(182,p 0x398c2aaa6420e1c318818c2)] ?_
  decide +kernel

theorem step12027 : Forces 15 137 12 [1,3,0,0,8,10,6,11,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xe9cc59d64b4a05a4e292612929134618830c2),(128,p 0xe9cc59d64b4a0524e292612929134618830c2),(256,p 0x1d398b2ea92940b1c318818c2),(513,p 0x1d318b2e99294091c318818c2)] ?_
  decide +kernel

theorem step12028 : Forces 15 137 12 [1,3,0,0,8,10,6,0,11,0,9,0,5,2] [] Required := by
  refine priced 10003 [(521,p 0xe9cc59d39492e5a0e29061282913c718838c2),(104,p 0x74e62cb94a493250710830b1c318818c2),(313,p 0x74e62cb94a493210710830b1c318818c2),(312,p 0x3a63165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step12029 : Forces 15 137 12 [1,3,0,0,8,10,6,0,0,11,9,0,5,2] [] Required := by
  refine priced 10004 [(115,p 0xe9cc58e628eae5a0e2d061482913c718838c2),(115,p 0xe9cc58e628eae5a0e290612828f3c618830c2),(230,p 0xe9cc58e628cae520e250610828f34518828c2),(345,p 0xe9cc58e628bae520e250610828f2c518828c2),(459,p 0x1d318b2a89083891c318818c2)] ?_
  decide +kernel

theorem step12030 : Forces 15 137 12 [1,3,0,0,8,10,6,0,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5293 : Forces 15 137 11 [1,3,0,0,8,10,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12025⟩, step12026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12027⟩, step12028⟩, step12029⟩, True.intro⟩, step12030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5294 : Forces 15 137 11 [1,3,0,0,8,0,6,10,0,0,9,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3ab96940a49c992628f2c518828c2),(1,p 0x1d398b3ab96940a49c990628d2c518828c2),(1,p 0x1d398b36b94940a49c990628d2c518828c2),(1,p 0x1d398b2ea92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step12031 : Forces 15 137 12 [1,3,0,0,8,0,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22183 : Forces 15 137 13 [1,3,11,0,8,0,6,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22184 : Forces 15 137 13 [1,3,11,12,8,0,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step31202 : Forces 15 137 14 [1,3,11,0,8,12,6,0,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31203 : Forces 15 137 14 [1,3,11,13,8,12,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41020 : Forces 15 137 17 [1,3,11,0,8,12,6,13,10,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41021 : Forces 15 137 17 [1,3,11,16,8,12,6,13,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41022 : Forces 15 137 17 [1,3,11,0,8,12,6,13,10,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step41023 : Forces 15 137 17 [1,3,11,0,8,12,6,13,10,0,9,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39245 : Forces 15 137 16 [1,3,11,0,8,12,6,13,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41022⟩, True.intro⟩, step41023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36559 : Forces 15 137 15 [1,3,11,0,8,12,6,13,10,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39245
  decide +kernel

theorem step31204 : Forces 15 137 14 [1,3,11,0,8,12,6,13,10,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36559
  decide +kernel

theorem step41024 : Forces 15 137 17 [1,3,11,0,8,12,6,0,10,13,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41025 : Forces 15 137 17 [1,3,11,16,8,12,6,0,10,13,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624b948389418420a),(2,p 0x3a731654941c420c),(2,p 0x398c26420e)] ?_
  decide +kernel

theorem step41026 : Forces 15 137 17 [1,3,11,0,8,12,6,16,10,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41027 : Forces 15 137 17 [1,3,11,0,8,12,6,0,10,13,9,16,5,2] [] Required := by
  refine collision 8 10 11 14 23 ?_
  decide +kernel

theorem step39246 : Forces 15 137 16 [1,3,11,0,8,12,6,0,10,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step41024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36560 : Forces 15 137 15 [1,3,11,0,8,12,6,0,10,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39246
  decide +kernel

theorem step31205 : Forces 15 137 14 [1,3,11,0,8,12,6,0,10,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36560
  decide +kernel

theorem step31206 : Forces 15 137 14 [1,3,11,0,8,12,6,0,10,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step22185 : Forces 15 137 13 [1,3,11,0,8,12,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31204⟩, True.intro⟩, step31205⟩, True.intro⟩, step31206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31207 : Forces 15 137 14 [1,3,11,0,8,0,6,12,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step31208 : Forces 15 137 14 [1,3,11,13,8,0,6,12,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step41028 : Forces 15 137 17 [1,3,11,0,8,13,6,12,10,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41029 : Forces 15 137 17 [1,3,11,16,8,13,6,12,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step42211 : Forces 15 137 18 [1,3,11,0,8,13,6,12,10,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42212 : Forces 15 137 18 [1,3,11,17,8,13,6,12,10,16,9,0,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step42213 : Forces 15 137 18 [1,3,11,0,8,13,6,12,10,16,9,17,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step41030 : Forces 15 137 17 [1,3,11,0,8,13,6,12,10,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41031 : Forces 15 137 17 [1,3,11,0,8,13,6,12,10,0,9,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step39247 : Forces 15 137 16 [1,3,11,0,8,13,6,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41030⟩, True.intro⟩, step41031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36561 : Forces 15 137 15 [1,3,11,0,8,13,6,12,10,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39247
  decide +kernel

theorem step31209 : Forces 15 137 14 [1,3,11,0,8,13,6,12,10,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36561
  decide +kernel

theorem step31210 : Forces 15 137 14 [1,3,11,0,8,0,6,12,10,13,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step31211 : Forces 15 137 14 [1,3,11,0,8,0,6,12,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step22186 : Forces 15 137 13 [1,3,11,0,8,0,6,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31208⟩, True.intro⟩, step31209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31210⟩, True.intro⟩, step31211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31212 : Forces 15 137 14 [1,3,11,0,8,0,6,0,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step31213 : Forces 15 137 14 [1,3,11,13,8,0,6,0,10,12,9,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step31214 : Forces 15 137 14 [1,3,11,0,8,13,6,0,10,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step31215 : Forces 15 137 14 [1,3,11,0,8,0,6,13,10,12,9,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31216 : Forces 15 137 14 [1,3,11,0,8,0,6,0,10,12,9,13,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step22187 : Forces 15 137 13 [1,3,11,0,8,0,6,0,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step31212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31213⟩, True.intro⟩, step31214⟩, True.intro⟩, step31215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22188 : Forces 15 137 13 [1,3,11,0,8,0,6,0,10,0,9,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12032 : Forces 15 137 12 [1,3,11,0,8,0,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22184⟩, True.intro⟩, step22185⟩, True.intro⟩, step22186⟩, True.intro⟩, step22187⟩, True.intro⟩, step22188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12033 : Forces 15 137 12 [1,3,0,11,8,0,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 49 [(4,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5992d49264a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22189 : Forces 15 137 13 [1,3,0,0,8,11,6,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step31217 : Forces 15 137 14 [1,3,12,0,8,11,6,0,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31218 : Forces 15 137 14 [1,3,12,13,8,11,6,0,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step31219 : Forces 15 137 14 [1,3,12,0,8,11,6,13,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31220 : Forces 15 137 14 [1,3,12,0,8,11,6,0,10,13,9,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step31221 : Forces 15 137 14 [1,3,12,0,8,11,6,0,10,0,9,13,5,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step22190 : Forces 15 137 13 [1,3,12,0,8,11,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31219⟩, True.intro⟩, step31220⟩, True.intro⟩, step31221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22191 : Forces 15 137 13 [1,3,0,12,8,11,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step22192 : Forces 15 137 13 [1,3,0,0,8,11,6,12,10,0,9,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x1d398b3a62922d4814a38f34518828c2),(208,p 0x1d398b365a922d4814a38f34518828c2),(417,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22193 : Forces 15 137 13 [1,3,0,0,8,11,6,0,10,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step22194 : Forces 15 137 13 [1,3,0,0,8,11,6,0,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12034 : Forces 15 137 12 [1,3,0,0,8,11,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22190⟩, step22191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22192⟩, True.intro⟩, step22193⟩, True.intro⟩, step22194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22195 : Forces 15 137 13 [1,3,0,0,8,0,6,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step31222 : Forces 15 137 14 [1,3,12,0,8,0,6,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step31223 : Forces 15 137 14 [1,3,12,13,8,0,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step31224 : Forces 15 137 14 [1,3,12,0,8,13,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step31225 : Forces 15 137 14 [1,3,12,0,8,0,6,11,10,13,9,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31226 : Forces 15 137 14 [1,3,12,0,8,0,6,11,10,0,9,13,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step22196 : Forces 15 137 13 [1,3,12,0,8,0,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31223⟩, True.intro⟩, step31224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31225⟩, True.intro⟩, step31226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22197 : Forces 15 137 13 [1,3,0,12,8,0,6,11,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(889,p 0x74e62ce96a48b520528e4c831439882c518828c2),(222,p 0x3a73165cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step22198 : Forces 15 137 13 [1,3,0,0,8,12,6,11,10,0,9,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x1d398b3a62922d4814a38f34518828c2),(208,p 0x1d398b365a922d4814a38f34518828c2),(417,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22199 : Forces 15 137 13 [1,3,0,0,8,0,6,11,10,12,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step22200 : Forces 15 137 13 [1,3,0,0,8,0,6,11,10,0,9,12,5,2] [] Required := by
  refine collision 6 8 11 13 17 ?_
  decide +kernel

theorem step12035 : Forces 15 137 12 [1,3,0,0,8,0,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22196⟩, step22197⟩, True.intro⟩, step22198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22199⟩, True.intro⟩, step22200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12036 : Forces 15 137 12 [1,3,0,0,8,0,6,0,10,11,9,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12037 : Forces 15 137 12 [1,3,0,0,8,0,6,0,10,0,9,11,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5295 : Forces 15 137 11 [1,3,0,0,8,0,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12032⟩, step12033⟩, True.intro⟩, step12034⟩, True.intro⟩, step12035⟩, True.intro⟩, step12036⟩, True.intro⟩, step12037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5296 : Forces 15 137 11 [1,3,0,0,8,0,6,0,0,10,9,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step5297 : Forces 15 137 11 [1,3,0,0,8,0,6,0,0,0,9,10,5,2] [] Required := by
  refine priced 10002 [(455,p 0x7595ca41c990628f34518828c2),(454,p 0x75754941c990628d2c518828c2),(455,p 0x5d54c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2389 : Forces 15 137 10 [1,3,0,0,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5291⟩, step5292⟩, True.intro⟩, step5293⟩, True.intro⟩, step5294⟩, step5295⟩, step5296⟩, True.intro⟩, step5297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2390 : Forces 15 137 10 [1,3,0,0,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2391 : Forces 15 137 10 [1,3,0,0,0,8,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c4a0c44f34518828c2),(2,p 0x75d5d754941c420c3cd24418820c2),(2,p 0x3abaaaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step2392 : Forces 15 137 10 [1,3,9,0,0,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x6575532108162108)] ?_
  decide +kernel

end Pure15L137
