import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5386 : Forces 15 137 11 [1,3,9,0,0,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step5387 : Forces 15 137 11 [1,3,9,10,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(71,p 0x1d74e5a8cae520e4d11ca40c51862883142),(638,p 0x1d74e5a8cae520e4d11ca40c51852882942),(71,p 0x1d74e5a8baa520e4d11ca40c51852882942),(142,p 0x3ac96b5154c941c7962948),(355,p 0x3ab96b5154c941c7962948),(71,p 0x3ab96b51544841c7962948),(70,p 0x3ab96b51521081e294a),(71,p 0x3ab96b51321081e294a)] ?_
  decide +kernel

theorem step12290 : Forces 15 137 12 [1,3,9,0,10,0,6,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step12291 : Forces 15 137 12 [1,3,9,11,10,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step12292 : Forces 15 137 12 [1,3,9,0,10,11,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 5001 [(222,p 0xeba72d47572d0714830941488e41872083902),(56,p 0xeba72d45d5290712830841478c41852082902),(611,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step12293 : Forces 15 137 12 [1,3,9,0,10,0,6,11,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xeba72d45ca4a0524e4c831468a41852082902),(555,p 0xeba62d45ca4a0524e4c831468a41852082902),(1111,p 0xc96b5894a4318c)] ?_
  decide +kernel

theorem step36595 : Forces 15 137 15 [1,3,9,0,10,0,6,0,11,8,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step36596 : Forces 15 137 15 [1,3,9,14,10,0,6,0,11,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step39331 : Forces 15 137 16 [1,3,9,0,10,14,6,0,11,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x75d396a18b497290712830841478c41852082902),(2,p 0x3ae96b50b5a4a92838841868841842082102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39332 : Forces 15 137 16 [1,3,9,15,10,14,6,0,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step41096 : Forces 15 137 17 [1,3,9,0,10,14,6,15,11,8,0,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a078c41852082902),(2,p 0x3ae96b50b5a468841842082102),(2,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step41097 : Forces 15 137 17 [1,3,9,16,10,14,6,15,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step41098 : Forces 15 137 17 [1,3,9,0,10,14,6,15,11,8,16,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step41099 : Forces 15 137 17 [1,3,9,0,10,14,6,15,11,8,0,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39333 : Forces 15 137 16 [1,3,9,0,10,14,6,15,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step41096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41098⟩, step41099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41100 : Forces 15 137 17 [1,3,9,0,10,14,6,0,11,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41101 : Forces 15 137 17 [1,3,9,16,10,14,6,0,11,8,15,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624b948389418420a),(2,p 0x3a731654941c420c),(2,p 0x398c26420e)] ?_
  decide +kernel

theorem step42226 : Forces 15 137 18 [1,3,9,0,10,14,6,16,11,8,15,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42227 : Forces 15 137 18 [1,3,9,17,10,14,6,16,11,8,15,0,5,2] [] Required := by
  refine collision 2 6 7 11 50 ?_
  decide +kernel

theorem step42228 : Forces 15 137 18 [1,3,9,0,10,14,6,16,11,8,15,17,5,2] [] Required := by
  refine collision 4 6 11 14 24 ?_
  decide +kernel

theorem step41102 : Forces 15 137 17 [1,3,9,0,10,14,6,16,11,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step42226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41103 : Forces 15 137 17 [1,3,9,0,10,14,6,0,11,8,15,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39334 : Forces 15 137 16 [1,3,9,0,10,14,6,0,11,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step41100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39335 : Forces 15 137 16 [1,3,9,0,10,14,6,0,11,8,0,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step36597 : Forces 15 137 15 [1,3,9,0,10,14,6,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step39331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39333⟩, True.intro⟩, True.intro⟩, step39334⟩, step39335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39336 : Forces 15 137 16 [1,3,9,0,10,0,6,14,11,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39337 : Forces 15 137 16 [1,3,9,15,10,0,6,14,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step39338 : Forces 15 137 16 [1,3,9,0,10,15,6,14,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step41104 : Forces 15 137 17 [1,3,9,0,10,0,6,14,11,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41105 : Forces 15 137 17 [1,3,9,16,10,0,6,14,11,8,15,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step42229 : Forces 15 137 18 [1,3,9,0,10,16,6,14,11,8,15,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42230 : Forces 15 137 18 [1,3,9,17,10,16,6,14,11,8,15,0,5,2] [] Required := by
  refine collision 1 5 6 10 39 ?_
  decide +kernel

theorem step42231 : Forces 15 137 18 [1,3,9,0,10,16,6,14,11,8,15,17,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step41106 : Forces 15 137 17 [1,3,9,0,10,16,6,14,11,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step42229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41107 : Forces 15 137 17 [1,3,9,0,10,0,6,14,11,8,15,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39339 : Forces 15 137 16 [1,3,9,0,10,0,6,14,11,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step41104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41105⟩, True.intro⟩, step41106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39340 : Forces 15 137 16 [1,3,9,0,10,0,6,14,11,8,0,15,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step36598 : Forces 15 137 15 [1,3,9,0,10,0,6,14,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step39336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39337⟩, True.intro⟩, step39338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39339⟩, step39340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39341 : Forces 15 137 16 [1,3,9,0,10,0,6,0,11,8,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39342 : Forces 15 137 16 [1,3,9,15,10,0,6,0,11,8,14,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863125ca41c99062873103186),(2,p 0x1d398b2a4a0e4473143188),(2,p 0x1cc61321071e318a)] ?_
  decide +kernel

theorem step41108 : Forces 15 137 17 [1,3,9,0,10,15,6,0,11,8,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41109 : Forces 15 137 17 [1,3,9,16,10,15,6,0,11,8,14,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step41110 : Forces 15 137 17 [1,3,9,0,10,15,6,16,11,8,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41111 : Forces 15 137 17 [1,3,9,0,10,15,6,0,11,8,14,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39343 : Forces 15 137 16 [1,3,9,0,10,15,6,0,11,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step41108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41112 : Forces 15 137 17 [1,3,9,0,10,0,6,15,11,8,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41113 : Forces 15 137 17 [1,3,9,16,10,0,6,15,11,8,14,0,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step41114 : Forces 15 137 17 [1,3,9,0,10,16,6,15,11,8,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41115 : Forces 15 137 17 [1,3,9,0,10,0,6,15,11,8,14,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39344 : Forces 15 137 16 [1,3,9,0,10,0,6,15,11,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step41112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41113⟩, True.intro⟩, step41114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39345 : Forces 15 137 16 [1,3,9,0,10,0,6,0,11,8,14,15,5,2] [] Required := by
  refine collision 9 11 11 14 22 ?_
  decide +kernel

theorem step36599 : Forces 15 137 15 [1,3,9,0,10,0,6,0,11,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step39341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39342⟩, True.intro⟩, step39343⟩, True.intro⟩, step39344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36600 : Forces 15 137 15 [1,3,9,0,10,0,6,0,11,8,0,14,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step31395 : Forces 15 137 14 [1,3,9,0,10,0,6,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step36595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36596⟩, True.intro⟩, step36597⟩, True.intro⟩, step36598⟩, True.intro⟩, True.intro⟩, step36599⟩, step36600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22510 : Forces 15 137 13 [1,3,9,0,10,0,6,0,11,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31395
  decide +kernel

theorem step12294 : Forces 15 137 12 [1,3,9,0,10,0,6,0,11,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22510
  decide +kernel

theorem step12295 : Forces 15 137 12 [1,3,9,0,10,0,6,0,0,8,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0xe9cc58e628baa520e44831468a41852082902),(1,p 0x63184c8420318c),(1,p 0x4c8420318c),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step12296 : Forces 15 137 12 [1,3,9,0,10,0,6,0,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac99084063182108)] ?_
  decide +kernel

theorem step5388 : Forces 15 137 11 [1,3,9,0,10,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12291⟩, True.intro⟩, step12292⟩, True.intro⟩, step12293⟩, step12294⟩, True.intro⟩, step12295⟩, step12296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5389 : Forces 15 137 11 [1,3,9,0,0,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5932108162108)] ?_
  decide +kernel

theorem step5390 : Forces 15 137 11 [1,3,9,0,0,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(211,p 0x1d74e5a8b96940a49c9a278a41852082902),(421,p 0x1d74e5a8b96940a49c9a268a41852082902),(210,p 0x1d74e5a8b94940a49c9a268a41852082902),(421,p 0x1d64b5a8a94940949c89e58841842082102),(105,p 0xe96b5894a47962108),(421,p 0x325ad625291a294a)] ?_
  decide +kernel

theorem step12297 : Forces 15 137 12 [1,3,9,0,0,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step12298 : Forces 15 137 12 [1,3,9,11,0,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step36601 : Forces 15 137 15 [1,3,9,0,11,0,6,0,10,8,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step36602 : Forces 15 137 15 [1,3,9,14,11,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xeba5ad42d692a4a0e4473143188)] ?_
  decide +kernel

theorem step39346 : Forces 15 137 16 [1,3,9,0,11,14,6,0,10,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x75d396a18b497290712830841478c41852082902),(2,p 0x3ae96b50b5a4a92838841868841842082102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39347 : Forces 15 137 16 [1,3,9,15,11,14,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x75d396a1cb4972d0714830a4144208),(322,p 0x3ae9cb50c5a4b948389418420a),(968,p 0x7572d6a22420e)] ?_
  decide +kernel

theorem step39348 : Forces 15 137 16 [1,3,9,0,11,14,6,15,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step41116 : Forces 15 137 17 [1,3,9,0,11,14,6,0,10,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41117 : Forces 15 137 17 [1,3,9,16,11,14,6,0,10,8,15,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step42232 : Forces 15 137 18 [1,3,9,0,11,14,6,16,10,8,15,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42233 : Forces 15 137 18 [1,3,9,17,11,14,6,16,10,8,15,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step42234 : Forces 15 137 18 [1,3,9,0,11,14,6,16,10,8,15,17,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step41118 : Forces 15 137 17 [1,3,9,0,11,14,6,16,10,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step42232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41119 : Forces 15 137 17 [1,3,9,0,11,14,6,0,10,8,15,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39349 : Forces 15 137 16 [1,3,9,0,11,14,6,0,10,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step41116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39350 : Forces 15 137 16 [1,3,9,0,11,14,6,0,10,8,0,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step36603 : Forces 15 137 15 [1,3,9,0,11,14,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step39346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39348⟩, True.intro⟩, True.intro⟩, step39349⟩, step39350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39351 : Forces 15 137 16 [1,3,9,0,11,0,6,14,10,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39352 : Forces 15 137 16 [1,3,9,15,11,0,6,14,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step39353 : Forces 15 137 16 [1,3,9,0,11,15,6,14,10,8,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step41120 : Forces 15 137 17 [1,3,9,0,11,0,6,14,10,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41121 : Forces 15 137 17 [1,3,9,16,11,0,6,14,10,8,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c83143188)] ?_
  decide +kernel

theorem step41122 : Forces 15 137 17 [1,3,9,0,11,16,6,14,10,8,15,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step41123 : Forces 15 137 17 [1,3,9,0,11,0,6,14,10,8,15,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39354 : Forces 15 137 16 [1,3,9,0,11,0,6,14,10,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step41120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41121⟩, True.intro⟩, step41122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39355 : Forces 15 137 16 [1,3,9,0,11,0,6,14,10,8,0,15,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step36604 : Forces 15 137 15 [1,3,9,0,11,0,6,14,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step39351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39352⟩, True.intro⟩, step39353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39354⟩, step39355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39356 : Forces 15 137 16 [1,3,9,0,11,0,6,0,10,8,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39357 : Forces 15 137 16 [1,3,9,15,11,0,6,0,10,8,14,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863125ca41c99062873103186),(2,p 0x1d398b2a4a0e4473143188),(2,p 0x1cc61321071e318a)] ?_
  decide +kernel

theorem step39358 : Forces 15 137 16 [1,3,9,0,11,15,6,0,10,8,14,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step41124 : Forces 15 137 17 [1,3,9,0,11,0,6,15,10,8,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41125 : Forces 15 137 17 [1,3,9,16,11,0,6,15,10,8,14,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step41126 : Forces 15 137 17 [1,3,9,0,11,16,6,15,10,8,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41127 : Forces 15 137 17 [1,3,9,0,11,0,6,15,10,8,14,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39359 : Forces 15 137 16 [1,3,9,0,11,0,6,15,10,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step41124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41125⟩, True.intro⟩, step41126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39360 : Forces 15 137 16 [1,3,9,0,11,0,6,0,10,8,14,15,5,2] [] Required := by
  refine collision 9 11 11 14 22 ?_
  decide +kernel

theorem step36605 : Forces 15 137 15 [1,3,9,0,11,0,6,0,10,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step39356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39357⟩, True.intro⟩, step39358⟩, True.intro⟩, step39359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36606 : Forces 15 137 15 [1,3,9,0,11,0,6,0,10,8,0,14,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a6ad42d692a520e44731458a41852082902),(834,p 0xb5ac89083873182108),(1666,p 0x2d6b1084073182108),(834,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step31396 : Forces 15 137 14 [1,3,9,0,11,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step36601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36602⟩, True.intro⟩, step36603⟩, True.intro⟩, step36604⟩, True.intro⟩, True.intro⟩, step36605⟩, step36606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22511 : Forces 15 137 13 [1,3,9,0,11,0,6,0,10,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31396
  decide +kernel

theorem step12299 : Forces 15 137 12 [1,3,9,0,11,0,6,0,10,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22511
  decide +kernel

theorem step12300 : Forces 15 137 12 [1,3,9,0,0,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step12301 : Forces 15 137 12 [1,3,9,0,0,0,6,11,10,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac6962108)] ?_
  decide +kernel

theorem step12302 : Forces 15 137 12 [1,3,9,0,0,0,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41caa278e41862083102),(416,p 0xe9cc58e62873125cb41caa278a41852082902)] ?_
  decide +kernel

theorem step12303 : Forces 15 137 12 [1,3,9,0,0,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5391 : Forces 15 137 11 [1,3,9,0,0,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12298⟩, step12299⟩, step12300⟩, True.intro⟩, step12301⟩, True.intro⟩, True.intro⟩, step12302⟩, step12303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5392 : Forces 15 137 11 [1,3,9,0,0,0,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1d398b1cc5195ca41c9a278a41852082902),(1,p 0x63184c84207962108)] ?_
  decide +kernel

theorem step5393 : Forces 15 137 11 [1,3,9,0,0,0,6,0,0,8,0,10,5,2] [] Required := by
  refine priced 9997 [(847,p 0xe9cb51754a41c8a268a41852082902),(170,p 0x325ad455121071e5922106),(169,p 0x5ad655121071e5922106),(170,p 0x16b59544841c7962108),(1017,p 0x16b59344841c7962108),(169,p 0x5ad64c84207962108),(339,p 0x16b5894a47962108)] ?_
  decide +kernel

theorem step2410 : Forces 15 137 10 [1,3,9,0,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5387⟩, step5388⟩, step5389⟩, True.intro⟩, step5390⟩, step5391⟩, True.intro⟩, step5392⟩, step5393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5394 : Forces 15 137 11 [1,3,0,9,0,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a2394834518828c2),(2,p 0x3ae96b51754941c89e314824418820c2),(2,p 0x3a5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5395 : Forces 15 137 11 [1,3,10,9,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(71,p 0x1d74e5a8cae520e4d11ca40c51862883142),(638,p 0x1d74e5a8cae520e4d11ca40c51852882942),(71,p 0x1d74e5a8baa520e4d11ca40c51852882942),(142,p 0x3ac96b5154c941c7962948),(355,p 0x3ab96b5154c941c7962948),(71,p 0x3ab96b51544841c7962948),(70,p 0x3ab96b51521081e294a),(71,p 0x3ab96b51321081e294a)] ?_
  decide +kernel

theorem step5396 : Forces 15 137 11 [1,3,0,9,10,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step12304 : Forces 15 137 12 [1,3,0,9,0,10,6,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12305 : Forces 15 137 12 [1,3,11,9,0,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0xeba72d475729071483111ca40e51872883942),(188,p 0xeba72d45d729071283111ca40c51862883142),(1510,p 0x1d64b5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step12306 : Forces 15 137 12 [1,3,0,9,11,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step12307 : Forces 15 137 12 [1,3,0,9,0,10,6,11,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0xeba72d45cb4a0524e29262239482c518828c2),(158,p 0xeba72d45ca4a0524e29262239482c518828c2),(477,p 0xeba72d45ca4a0524e25262239482c518828c2),(317,p 0xeba62d45ca4a0524e25261e314824418820c2),(159,p 0x7592d6a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step22512 : Forces 15 137 13 [1,3,0,9,0,10,6,0,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22513 : Forces 15 137 13 [1,3,12,9,0,10,6,0,11,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22514 : Forces 15 137 13 [1,3,0,9,12,10,6,0,11,8,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22515 : Forces 15 137 13 [1,3,0,9,0,10,6,12,11,8,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d42d692239482c518828c2),(666,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22516 : Forces 15 137 13 [1,3,0,9,0,10,6,0,11,8,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22517 : Forces 15 137 13 [1,3,0,9,0,10,6,0,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12308 : Forces 15 137 12 [1,3,0,9,0,10,6,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22513⟩, True.intro⟩, step22514⟩, True.intro⟩, True.intro⟩, step22515⟩, True.intro⟩, True.intro⟩, step22516⟩, step22517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12309 : Forces 15 137 12 [1,3,0,9,0,10,6,0,0,8,11,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12310 : Forces 15 137 12 [1,3,0,9,0,10,6,0,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5397 : Forces 15 137 11 [1,3,0,9,0,10,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12305⟩, True.intro⟩, step12306⟩, True.intro⟩, True.intro⟩, step12307⟩, step12308⟩, True.intro⟩, step12309⟩, step12310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5398 : Forces 15 137 11 [1,3,0,9,0,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0x18c6094a4318c),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step12311 : Forces 15 137 12 [1,3,0,9,0,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12312 : Forces 15 137 12 [1,3,11,9,0,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step12313 : Forces 15 137 12 [1,3,0,9,11,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step22518 : Forces 15 137 13 [1,3,0,9,0,11,6,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22519 : Forces 15 137 13 [1,3,12,9,0,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d396a1cb4972d071483111ca40e51862883142),(1111,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step22520 : Forces 15 137 13 [1,3,0,9,12,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22521 : Forces 15 137 13 [1,3,0,9,0,11,6,12,10,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22522 : Forces 15 137 13 [1,3,0,9,0,11,6,0,10,8,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22523 : Forces 15 137 13 [1,3,0,9,0,11,6,0,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12314 : Forces 15 137 12 [1,3,0,9,0,11,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22519⟩, True.intro⟩, step22520⟩, True.intro⟩, True.intro⟩, step22521⟩, True.intro⟩, True.intro⟩, step22522⟩, step22523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12315 : Forces 15 137 12 [1,3,0,9,0,0,6,11,10,8,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a18b48b5a0aa239482c518828c2),(1,p 0x3ae9ab50b5a49a239482c518828c2),(1,p 0x1d64b5a889a294824418820c2)] ?_
  decide +kernel

theorem step12316 : Forces 15 137 12 [1,3,0,9,0,0,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e62873125cb41caa239483c618830c2),(1,p 0xe9cc58e62863125ca41c99e39482c518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step12317 : Forces 15 137 12 [1,3,0,9,0,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5399 : Forces 15 137 11 [1,3,0,9,0,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12312⟩, True.intro⟩, step12313⟩, step12314⟩, True.intro⟩, step12315⟩, True.intro⟩, True.intro⟩, step12316⟩, step12317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5400 : Forces 15 137 11 [1,3,0,9,0,0,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(159,p 0x1d398b1cc5195cb41caa2394834518828c2),(555,p 0x1d398b1cc5195ca41c9a2394834518828c2),(159,p 0x1d398b1cc5175ca41c99e39482c518828c2),(159,p 0x1d398b18c51754941c89e294824418820c2),(79,p 0x3a631655121071e294a24418820c2)] ?_
  decide +kernel

theorem step12318 : Forces 15 137 12 [1,3,0,9,0,0,6,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12319 : Forces 15 137 12 [1,3,11,9,0,0,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step12320 : Forces 15 137 12 [1,3,0,9,11,0,6,0,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8cae520e4c8314398834518828c2),(527,p 0x74d5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12321 : Forces 15 137 12 [1,3,0,9,0,11,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step12322 : Forces 15 137 12 [1,3,0,9,0,0,6,11,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step22524 : Forces 15 137 13 [1,3,0,9,0,0,6,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22525 : Forces 15 137 13 [1,3,12,9,0,0,6,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22526 : Forces 15 137 13 [1,3,0,9,12,0,6,0,11,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31397 : Forces 15 137 14 [1,3,0,9,0,12,6,0,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31398 : Forces 15 137 14 [1,3,13,9,0,12,6,0,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31399 : Forces 15 137 14 [1,3,0,9,13,12,6,0,11,8,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31400 : Forces 15 137 14 [1,3,0,9,0,12,6,13,11,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31401 : Forces 15 137 14 [1,3,0,9,0,12,6,0,11,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22527 : Forces 15 137 13 [1,3,0,9,0,12,6,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31398⟩, True.intro⟩, step31399⟩, True.intro⟩, True.intro⟩, step31400⟩, True.intro⟩, True.intro⟩, step31401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22528 : Forces 15 137 13 [1,3,0,9,0,0,6,12,11,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d396a18b48b5a0aa239482c518828c2),(151,p 0xe9cb50b5a4aa239482c518828c2),(303,p 0xe9cb50b5a49a239482c518828c2),(303,p 0x64b5a889a294824418820c2)] ?_
  decide +kernel

theorem step22529 : Forces 15 137 13 [1,3,0,9,0,0,6,0,11,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12323 : Forces 15 137 12 [1,3,0,9,0,0,6,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step22524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22525⟩, True.intro⟩, step22526⟩, step22527⟩, True.intro⟩, step22528⟩, True.intro⟩, True.intro⟩, step22529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12324 : Forces 15 137 12 [1,3,0,9,0,0,6,0,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c9a2394834518828c2),(2,p 0x1754941c89e314824418820c2),(2,p 0x55321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5401 : Forces 15 137 11 [1,3,0,9,0,0,6,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12319⟩, True.intro⟩, step12320⟩, step12321⟩, True.intro⟩, step12322⟩, step12323⟩, True.intro⟩, step12324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2411 : Forces 15 137 10 [1,3,0,9,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5395⟩, True.intro⟩, step5396⟩, step5397⟩, True.intro⟩, step5398⟩, step5399⟩, True.intro⟩, step5400⟩, step5401⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
