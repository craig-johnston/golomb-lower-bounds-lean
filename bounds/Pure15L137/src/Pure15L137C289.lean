import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1135 : Forces 15 137 8 [1,0,0,0,0,0,6,0,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebae98a49729072689e6962882),(2,p 0xebab96a49525072279a4922082),(2,p 0xeaea94a49321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step3132 : Forces 15 137 10 [1,7,0,0,0,0,6,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7682 : Forces 15 137 11 [1,7,9,0,0,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7683 : Forces 15 137 11 [1,7,9,10,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x1d75d39492e5a0e5531ca40e51862883142),(322,p 0x1d7572d492a520e44f18a40a51852882942),(645,p 0x3adae5a924c941c79a2948),(323,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step16785 : Forces 15 137 12 [1,7,9,0,10,0,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16786 : Forces 15 137 12 [1,7,9,11,10,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16787 : Forces 15 137 12 [1,7,9,0,10,11,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step16788 : Forces 15 137 12 [1,7,9,0,10,0,6,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step16789 : Forces 15 137 12 [1,7,9,0,10,0,6,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(364,p 0xeba72d439692e5a0e54931478e41862083102),(282,p 0xeba72d439692e520e4c931478c41852082902),(122,p 0xeba5ad42d692a520e44731468a41852082902),(101,p 0x74b5aca92838f18c5162106),(404,p 0x1d2d6b1284063182108)] ?_
  decide +kernel

theorem step16790 : Forces 15 137 12 [1,7,9,0,10,0,6,0,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(343,p 0xe9cc59d39492e5a0e54931478e41862083102),(49,p 0xe9cc59d39492e520e4c931478c41852082902),(686,p 0xe9cc5972d492a4a0e44731458a41842082102),(147,p 0x3a73165cb524992838f1cc5162106),(99,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step16791 : Forces 15 137 12 [1,7,9,0,10,0,6,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7684 : Forces 15 137 11 [1,7,9,0,10,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16786⟩, True.intro⟩, step16787⟩, True.intro⟩, step16788⟩, True.intro⟩, step16789⟩, step16790⟩, step16791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7685 : Forces 15 137 11 [1,7,9,0,0,10,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step7686 : Forces 15 137 11 [1,7,9,0,0,0,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step7687 : Forces 15 137 11 [1,7,9,0,0,0,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 5001 [(244,p 0x1d74e5a872d25cb41caa678e41862083102),(61,p 0x1d74e5a872d25ca41caa278c41852082902),(15,p 0x1d74b5a85ad254941c79e58a41842082102),(107,p 0x1d64b5a85ad254941c79a58841842082102),(15,p 0x3a5ad625081e5922106),(259,p 0xe96b5894206962108)] ?_
  decide +kernel

theorem step7688 : Forces 15 137 11 [1,7,9,0,0,0,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7689 : Forces 15 137 11 [1,7,9,0,0,0,6,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(750,p 0xeb25a9254941c89e58a41842082102),(500,p 0xeae5a924c941c79e58841842082102),(83,p 0xbaa52924c941c79a58841842082102),(667,p 0x2ea94a49321071e6922106),(83,p 0x2ea94a49321071e5922106),(167,p 0xbaa529221081e5922106),(750,p 0x2ea94a4884207962108)] ?_
  decide +kernel

theorem step3133 : Forces 15 137 10 [1,7,9,0,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7683⟩, step7684⟩, step7685⟩, True.intro⟩, step7686⟩, True.intro⟩, step7687⟩, step7688⟩, step7689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3134 : Forces 15 137 10 [1,7,0,9,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(312,p 0x3aeba629254a41c99e39482c518828c2),(313,p 0x3aeb65a9254a41c99e39482c518828c2),(625,p 0x3aeb25a9254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step7690 : Forces 15 137 11 [1,7,0,0,9,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16792 : Forces 15 137 12 [1,7,10,0,9,0,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16793 : Forces 15 137 12 [1,7,10,11,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16794 : Forces 15 137 12 [1,7,10,0,9,11,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step16795 : Forces 15 137 12 [1,7,10,0,9,0,6,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step16796 : Forces 15 137 12 [1,7,10,0,9,0,6,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(364,p 0xeba72d439692e5a0e54931478e41862083102),(282,p 0xeba72d439692e520e4c931478c41852082902),(122,p 0xeba5ad42d692a520e44731468a41852082902),(101,p 0x74b5aca92838f18c5162106),(404,p 0x1d2d6b1284063182108)] ?_
  decide +kernel

theorem step16797 : Forces 15 137 12 [1,7,10,0,9,0,6,0,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(343,p 0xe9cc59d39492e5a0e54931478e41862083102),(49,p 0xe9cc59d39492e520e4c931478c41852082902),(686,p 0xe9cc5972d492a4a0e44731458a41842082102),(147,p 0x3a73165cb524992838f1cc5162106),(99,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step16798 : Forces 15 137 12 [1,7,10,0,9,0,6,0,4,0,0,11,3,2] [] Required := by
  refine priced 10000 [(132,p 0x75d39492e520e4c931478c41852082902),(526,p 0x75d39492a520e4c931478c41852082902),(131,p 0x7572d492a4a0e3c731458a41842082102),(264,p 0x1b54a524992838f1cc5162106),(394,p 0x1754a524992838f18c5162106)] ?_
  decide +kernel

theorem step7691 : Forces 15 137 11 [1,7,10,0,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16793⟩, True.intro⟩, step16794⟩, True.intro⟩, step16795⟩, True.intro⟩, step16796⟩, step16797⟩, step16798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7692 : Forces 15 137 11 [1,7,0,10,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 99 [(5,p 0x1d75d39492e520e4c9314398834518828c2),(3,p 0x1d7592d492a520e4c831439882c518828c2),(1,p 0x1d7572d492a520e4c731439882c518828c2),(1,p 0x1d7572d492a4a0e44731431882c518828c2),(1,p 0xeaea94a49321071e318a24318818c2)] ?_
  decide +kernel

theorem step7693 : Forces 15 137 11 [1,7,0,0,9,10,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(275,p 0x1d75d39492e5a0e290612828f3c618830c2),(275,p 0x1d75d39492e520e290612828f3c618830c2),(153,p 0xebab96a495250712830d2c418820c2),(214,p 0x75d5ca524992838b24318818c2),(276,p 0x75954a524992838b1c318818c2),(30,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7694 : Forces 15 137 11 [1,7,0,0,9,0,6,10,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1d75d394916a40b51c992628f34518828c2),(454,p 0x1d7572d4914a40a51c990628d2c518828c2),(455,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step7695 : Forces 15 137 11 [1,7,0,0,9,0,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 10002 [(220,p 0x1d74e5a872d25cb41ca92628f34618830c2),(221,p 0x1d74e5a872d25ca41ca92628f34618830c2),(220,p 0x1d74e5a872d25ca41ca92628f34518828c2),(88,p 0x1d74c5a85ad254a41c88e628d2c518828c2),(88,p 0xeae5ad454941c78c628b24318818c2),(396,p 0x3a5ad625080c630b1c318818c2)] ?_
  decide +kernel

theorem step7696 : Forces 15 137 11 [1,7,0,0,9,0,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x1d398b3a72925ca41c992628f34518828c2),(555,p 0x1d398b2e5a9254941c98e628d2c418820c2)] ?_
  decide +kernel

theorem step7697 : Forces 15 137 11 [1,7,0,0,9,0,6,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(714,p 0xeba729254a41c992628f34518828c2),(715,p 0xcaa52924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step3135 : Forces 15 137 10 [1,7,0,0,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7691⟩, step7692⟩, True.intro⟩, step7693⟩, True.intro⟩, step7694⟩, True.intro⟩, step7695⟩, step7696⟩, step7697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3136 : Forces 15 137 10 [1,7,0,0,0,9,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(128,p 0x3aeba72925cb41c520c4d13c718838c2),(383,p 0x3aeba72925ca41c520c4cf3c518828c2),(337,p 0x3aeae5a9254941c4a0c3cd24418820c2),(197,p 0x3aeae52924c941c420c3cb24418820c2),(24,p 0x1d5d5294926420e3491c318818c2),(197,p 0x75754a52442102c91c318818c2)] ?_
  decide +kernel

theorem step3137 : Forces 15 137 10 [1,7,0,0,0,0,6,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step3138 : Forces 15 137 10 [1,7,0,0,0,0,6,0,4,9,0,0,3,2] [] Required := by
  refine priced 9997 [(139,p 0x3ae9cb50e5a4b9683954cf3c618830c2),(139,p 0x3ae9cb50e5a4b9483954cf34518828c2),(416,p 0x3ae9cb50e5a4b94839544f34518828c2),(139,p 0x3ab96b50b5a4a92838f34b24418820c2),(417,p 0x74b5ac990838f34b24318818c2)] ?_
  decide +kernel

theorem step3139 : Forces 15 137 10 [1,7,0,0,0,0,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 10006 [(69,p 0x3a731674e524b9683954d13c718838c2),(70,p 0x3a731674e524b9683954cf3c618830c2),(417,p 0x3a731674d524b9683934cf34518828c2),(138,p 0x3a73165cb52499283913cb2c418820c2),(487,p 0x3a73165cb52499283913cb24418820c2)] ?_
  decide +kernel

theorem step7698 : Forces 15 137 11 [1,7,0,0,0,0,6,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7699 : Forces 15 137 11 [1,7,10,0,0,0,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(750,p 0xeb25a9254941c89e58a41842082102),(500,p 0xeae5a924c941c79e58841842082102),(83,p 0xbaa52924c941c79a58841842082102),(667,p 0x2ea94a49321071e6922106),(83,p 0x2ea94a49321071e5922106),(167,p 0xbaa529221081e5922106),(750,p 0x2ea94a4884207962108)] ?_
  decide +kernel

theorem step7700 : Forces 15 137 11 [1,7,0,10,0,0,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(476,p 0xeba729254a41c9a2394834518828c2),(476,p 0xeb25a9254a41c99e39482c418820c2),(477,p 0xcaa52924c941c79a294824318818c2)] ?_
  decide +kernel

theorem step7701 : Forces 15 137 11 [1,7,0,0,10,0,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0xeba729254a41c992628f34518828c2),(715,p 0xcaa52924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step7702 : Forces 15 137 11 [1,7,0,0,0,10,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10002 [(270,p 0xeba729254a41c520c4cf34518828c2),(271,p 0xeba729254a41c4a0c4cf34518828c2),(540,p 0xeae5a9254941c4a0c3cd2c418820c2),(270,p 0x1754a5244a102c91c318818c2)] ?_
  decide +kernel

theorem step7703 : Forces 15 137 11 [1,7,0,0,0,0,6,10,4,0,0,9,3,2] [] Required := by
  refine collision 7 9 11 14 14 ?_
  decide +kernel

theorem step7704 : Forces 15 137 11 [1,7,0,0,0,0,6,0,4,10,0,9,3,2] [] Required := by
  refine collision 8 10 11 14 14 ?_
  decide +kernel

theorem step7705 : Forces 15 137 11 [1,7,0,0,0,0,6,0,4,0,10,9,3,2] [] Required := by
  refine priced 10000 [(157,p 0x74e524b9483934cf2c518828c2),(217,p 0x74d524a94839344f2c418820c2),(571,p 0x64b52499283913cd2c418820c2),(59,p 0x64b524992838f3cd2c418820c2),(236,p 0x5ca524992838f3cb24318818c2),(335,p 0x5ca524992838f3cb1c318818c2),(236,p 0x5ca524992838f2cb1c318818c2)] ?_
  decide +kernel

theorem step3140 : Forces 15 137 10 [1,7,0,0,0,0,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7699⟩, step7700⟩, step7701⟩, step7702⟩, True.intro⟩, step7703⟩, True.intro⟩, step7704⟩, step7705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1679 : Forces 15 137 9 [1,7,0,0,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3133⟩, step3134⟩, step3135⟩, step3136⟩, True.intro⟩, step3137⟩, True.intro⟩, step3138⟩, step3139⟩, step3140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1136 : Forces 15 137 8 [1,7,0,0,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1679
  decide +kernel

theorem step1137 : Forces 15 137 8 [1,0,7,0,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(172,p 0x75d74e524b9683954cf1c831a3082),(58,p 0x75d74e524b9683954cf1c83162882),(230,p 0x75d74e524b9483934cf1c83162882),(574,p 0x75d5cb524a9283913cb1483122082),(345,p 0x75754a524990838f34910830e1882)] ?_
  decide +kernel

theorem step1138 : Forces 15 137 8 [1,0,0,7,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(103,p 0x75d74e524b9483954472906962882),(359,p 0x75d74c524b9483934472906962882),(103,p 0x75d74c524a9483934472906962882),(377,p 0x75d64b524a9483933c72905922082),(68,p 0x75d5cb524a9283913c72905922082),(17,p 0x75d5cb524a9283913c62904922082),(69,p 0x75d5cb52499283913c62904922082),(120,p 0x75754a524992838f2c52904922082),(222,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1139 : Forces 15 137 8 [1,0,0,0,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(133,p 0x75d74e524b96839524c51e79a3082),(444,p 0x75d74e524b94839324c51e6962882),(95,p 0x75d64b524a94839320c51a5962882),(64,p 0x75d64b524a9283931cc51a5962882),(95,p 0x75d5cb524a9283931cc5165962882),(329,p 0x75954a524992838f1cc51648e1882),(26,p 0x1d5d52949264a0e18c61648e1882)] ?_
  decide +kernel

theorem step1140 : Forces 15 137 8 [1,0,0,0,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(108,p 0x75d74e524e94838a41899e79a3082),(215,p 0x75d74e524b94838a41899e79a3082),(107,p 0x75d74e524b94838a41899e69a3082),(645,p 0x75d5cb524a92838841879a4922082),(215,p 0x3abaa52924c841c69238e1882)] ?_
  decide +kernel

theorem step1141 : Forces 15 137 8 [1,0,0,0,0,0,6,7,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(223,p 0x75d74e52472902d472a9a269a3082),(168,p 0x75d74d5245a9029472699a6962882),(56,p 0x75d64b5245a9029472699a5962882),(559,p 0x3aeae5a9229482679a5922082),(55,p 0x3acaa529229481a69648e1882),(168,p 0x1d5d529491a69648e1882),(112,p 0x1d5d529491a59238e1882),(112,p 0x14a50a1082)] ?_
  decide +kernel

theorem step1142 : Forces 15 137 8 [1,0,0,0,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(109,p 0x75d396a1cb49729072a99e79a3082),(465,p 0x75d396a1cb49729072a99e6962882),(109,p 0x75d396a1cb49529072a79e6962882),(27,p 0x75d396a1cb49529072679e6962882),(205,p 0x7572d6a16b49525071e6964922082),(55,p 0xe96b59525071e69648e1882),(205,p 0x3a5ad629081e69648e1882),(27,p 0x1d2d6b1e59248e1882)] ?_
  decide +kernel

theorem step1143 : Forces 15 137 8 [1,0,0,0,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62ce9ca4972d072699e69a3082),(69,p 0x74e62cb96a49525072679a5922082),(208,p 0x74e62cb96a49525072279a5922082),(139,p 0x74e62cb96a49525072279a4922082),(278,p 0x74e62cb96a4952507227964922082),(70,p 0x74e62cb96a49525072279648e1882),(69,p 0x74e62cb96a49525071e79648e1882)] ?_
  decide +kernel

theorem step1144 : Forces 15 137 8 [1,0,0,0,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(309,p 0x3ae9ca49729072699e6962882),(206,p 0x3ae9ca49529072699e6962882),(413,p 0x3ab96a49525072279a4922082),(515,p 0x32a94a49321071e69648e1882),(103,p 0x2a529225081a59238a1082),(103,p 0x529425081a59238a1082),(104,p 0xa528421018c61238a1082)] ?_
  decide +kernel

theorem step589 : Forces 15 137 7 [1,0,0,0,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1136⟩, step1137⟩, step1138⟩, step1139⟩, step1140⟩, True.intro⟩, step1141⟩, True.intro⟩, step1142⟩, step1143⟩, step1144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step590 : Forces 15 137 7 [1,0,0,0,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(223,p 0xebae9ca48e520baa9a269a3082),(168,p 0xebae9aa48b520aa699a6962882),(56,p 0xebac96a48b520aa699a5962882),(559,p 0xebab96a48a5209a679a5922082),(55,p 0xeb2a94a48a52099a69648e1882),(168,p 0x75754a52489a69648e1882),(112,p 0x75754a52489a59238e1882),(112,p 0x14a50a1082)] ?_
  decide +kernel

theorem step591 : Forces 15 137 7 [1,0,0,0,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10000 [(109,p 0xeba72d439692eaaa99e79a3082),(465,p 0xeba72d439692eaaa99e6962882),(109,p 0xeba72d439692aaaa79e6962882),(27,p 0xeba72d439692aaa679e6962882),(205,p 0xeae5ad42d692a99e6964922082),(55,p 0x1d2d6b2a99e69648e1882),(205,p 0x1d2d6b2a79e69648e1882),(27,p 0x74b5ac79e59248e1882)] ?_
  decide +kernel

theorem step592 : Forces 15 137 7 [1,0,0,0,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492eba699e69a3082),(69,p 0xe9cc5972d492a9a679a5922082),(208,p 0xe9cc5972d492a9a279a5922082),(139,p 0xe9cc5972d492a9a279a4922082),(278,p 0xe9cc5972d492a9a27964922082),(70,p 0xe9cc5972d492a9a279648e1882),(69,p 0xe9cc5972d492a99e79648e1882)] ?_
  decide +kernel

theorem step593 : Forces 15 137 7 [1,0,0,0,0,0,0,0,4,0,0,6,3,2] [] Required := by
  refine priced 9998 [(309,p 0x75d39492eaa699e6962882),(206,p 0x75d39492aaa699e6962882),(413,p 0x7572d492a9a279a4922082),(515,p 0x65529492689e69648e1882),(103,p 0x1529492679a59238a1082),(103,p 0x294a2679a59238a1082),(104,p 0x529444f18c61238a1082)] ?_
  decide +kernel

theorem step594 : Forces 15 137 7 [1,0,0,0,0,0,0,0,0,4,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x1d74e5a8caeaa689e6962882),(2,p 0x1d74b5a8baa9a279a4922082),(2,p 0x74b5acaa689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1680 : Forces 15 137 9 [1,6,0,0,0,0,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0xeba72d465755344f34518828c2),(2,p 0xeba5ad45d54d13cd24418820c2),(2,p 0x3a5ad655344f3491c318818c2)] ?_
  decide +kernel

theorem step3141 : Forces 15 137 10 [1,6,8,0,0,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa9a278c41852082902),(2,p 0x75d2d6a2eaa689e68841842082102),(2,p 0x1d2d6b2a9a279a2108)] ?_
  decide +kernel

theorem step3142 : Forces 15 137 10 [1,6,8,9,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0x3ae9cb51b5d55511ca40c51862883142),(284,p 0x3ae9cb51b5d55511ca40c51852882942),(284,p 0x3ae9cb5175d55511ca40c51852882942),(113,p 0x3ae9cb51755545118a40a51852882942),(114,p 0xeba72d45d55513c62902946),(114,p 0x1d5cb5a8aa689e314a),(113,p 0x74b5acaa689e314a),(114,p 0xe6309a279a294a)] ?_
  decide +kernel

theorem step7706 : Forces 15 137 11 [1,6,8,0,9,0,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d54c831478c41852082902),(2,p 0x3ae96b51755344731468841842082102),(2,p 0xe96b5954d13c63142108)] ?_
  decide +kernel

theorem step7707 : Forces 15 137 11 [1,6,8,10,9,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d396a32baa99062873103186),(2,p 0x3ae96b5175534473143188),(2,p 0x74b5acaa689e318a)] ?_
  decide +kernel

theorem step7708 : Forces 15 137 11 [1,6,8,0,9,10,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x1d74e5a8daea94730839478c41862083102),(715,p 0xeae5ad45514473982108)] ?_
  decide +kernel

theorem step16799 : Forces 15 137 12 [1,6,8,0,9,0,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16800 : Forces 15 137 12 [1,6,8,11,9,0,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16801 : Forces 15 137 12 [1,6,8,0,9,11,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(161,p 0xeba72d47572d0714830a41478e41862083102),(323,p 0xeba72d4657290712830841478c41852082902),(322,p 0xeba72d45d5290710830841478c41852082902),(646,p 0x3ab96b5154c841c2108)] ?_
  decide +kernel

theorem step16802 : Forces 15 137 12 [1,6,8,0,9,0,10,11,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xeba72d45cb4a0524e4c831468c41852082902),(417,p 0x1d5cb5a8a92940f18c5162106),(417,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step16803 : Forces 15 137 12 [1,6,8,0,9,0,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step16804 : Forces 15 137 12 [1,6,8,0,9,0,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step16805 : Forces 15 137 12 [1,6,8,0,9,0,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7709 : Forces 15 137 11 [1,6,8,0,9,0,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16800⟩, True.intro⟩, step16801⟩, True.intro⟩, step16802⟩, step16803⟩, True.intro⟩, step16804⟩, step16805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7710 : Forces 15 137 11 [1,6,8,0,9,0,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(725,p 0x1d74e5a8b9694154c831468c41852082902),(145,p 0x1d74e5a8b94941544831468c41852082902),(289,p 0x7572d6a2a525044f18c5162106),(435,p 0x1d5cb5a8a9294113c63142108),(145,p 0x1e318c)] ?_
  decide +kernel

theorem step7711 : Forces 15 137 11 [1,6,8,0,9,0,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step7712 : Forces 15 137 11 [1,6,8,0,9,0,0,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step7713 : Forces 15 137 11 [1,6,8,0,9,0,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step3143 : Forces 15 137 10 [1,6,8,0,9,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7707⟩, True.intro⟩, step7708⟩, step7709⟩, step7710⟩, step7711⟩, True.intro⟩, step7712⟩, step7713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3144 : Forces 15 137 10 [1,6,8,0,0,9,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(267,p 0x3ae9cb51d5d528e62278c41862083102),(400,p 0x3ae9cb5175d528e62268c41852082902),(133,p 0x3ae9cb51755520e62268a41852082902),(267,p 0xeae5ad45534473986922106),(400,p 0xeae5ad45514473986922106)] ?_
  decide +kernel

theorem step7714 : Forces 15 137 11 [1,6,8,0,0,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step7715 : Forces 15 137 11 [1,6,8,10,0,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10005 [(65,p 0x1d74e5a8eae5a0e55320a40e51872883942),(129,p 0x1d74e5a8cae5a0e5511ca40c51852882942),(387,p 0x1d74e5a8cae520e4d11ca40c51852882942),(129,p 0x1d74e5a8cae520e4d11ca40a51852882942),(64,p 0x3ac96b5154c941c89e2948),(387,p 0x3ab96b5154c841c79a2948),(452,p 0xeae5ad455121071e294a)] ?_
  decide +kernel

theorem step16806 : Forces 15 137 12 [1,6,8,0,10,0,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16807 : Forces 15 137 12 [1,6,8,11,10,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16808 : Forces 15 137 12 [1,6,8,0,10,11,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(43,p 0xeba72d47572d0714830a41478e41862083102),(86,p 0xeba72d4757290714830841478e41862083102),(431,p 0xeba72d4657290712830841478c41852082902),(259,p 0xeba72d45d5290712830841478c41852082902),(603,p 0x3ab96b5154c841c2108)] ?_
  decide +kernel

theorem step16809 : Forces 15 137 12 [1,6,8,0,10,0,9,11,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xeba72d45cb4a0524e4c831468c41852082902),(417,p 0x1d5cb5a8a92940f18c5162106),(417,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step16810 : Forces 15 137 12 [1,6,8,0,10,0,9,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step16811 : Forces 15 137 12 [1,6,8,0,10,0,9,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step16812 : Forces 15 137 12 [1,6,8,0,10,0,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7716 : Forces 15 137 11 [1,6,8,0,10,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16807⟩, True.intro⟩, step16808⟩, True.intro⟩, step16809⟩, step16810⟩, True.intro⟩, step16811⟩, step16812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7717 : Forces 15 137 11 [1,6,8,0,0,10,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(149,p 0x1d74e5a8eae5a0e29062278c41852082902),(150,p 0x1d74e5a8cae520e29062278c41852082902),(298,p 0x1d74e5a8bae520e29062278c41852082902),(149,p 0x1d74e5a8bae520e25062278c41852082902),(896,p 0x3ab96b51544841c6922106)] ?_
  decide +kernel

theorem step7718 : Forces 15 137 11 [1,6,8,0,0,0,9,10,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(355,p 0x1d74e5a8b96940a49caa278c41852082902),(212,p 0x1d74e5a8b96940a49c9a268a41852082902),(355,p 0x1d74e5a8b94940a49c9a268a41852082902),(284,p 0x3ab96b51529281e6922106),(142,p 0xeae5ad429291e6922106),(141,p 0x3ab96b50a4a47962108)] ?_
  decide +kernel

theorem step7719 : Forces 15 137 11 [1,6,8,0,0,0,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step7720 : Forces 15 137 11 [1,6,8,0,0,0,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step7721 : Forces 15 137 11 [1,6,8,0,0,0,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step3145 : Forces 15 137 10 [1,6,8,0,0,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7715⟩, step7716⟩, step7717⟩, True.intro⟩, step7718⟩, step7719⟩, True.intro⟩, step7720⟩, step7721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3146 : Forces 15 137 10 [1,6,8,0,0,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(811,p 0x3ae9cb5172d282a9a268c41852082902),(270,p 0x3ac96b51529282289a58841842082102),(541,p 0x3ab96b51525282279a2108)] ?_
  decide +kernel

theorem step3147 : Forces 15 137 10 [1,6,8,0,0,0,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10004 [(60,p 0x3ae9cb50e5a4baeaa278c41862083102),(422,p 0x3ae9cb50e5a4baaaa278c41862083102),(60,p 0x3ae9cb50e5a4baaaa268c41852082902),(121,p 0x3ae9cb50d5a4baa9a268a41852082902),(602,p 0x7572d6a2a89e6962106),(121,p 0x7572d6a2689e6922106)] ?_
  decide +kernel

theorem step3148 : Forces 15 137 10 [1,6,8,0,0,0,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0x3a7316398a36baaaa278c41862083102),(284,p 0x3a7316398a36baaaa278c41852082902),(284,p 0x3a7316398a2ebaaaa278c41852082902),(113,p 0x3a7316398a2eaaa8a268a41852082902),(114,p 0x3a7316398a2eaaa89e68a41842082102),(114,p 0xe630aa689e6922106),(113,p 0x398c2a9a279a2108),(114,p 0x398c2689e6962108)] ?_
  decide +kernel

theorem step3149 : Forces 15 137 10 [1,6,8,0,0,0,0,0,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1681 : Forces 15 137 9 [1,6,8,0,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step3141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3142⟩, step3143⟩, step3144⟩, step3145⟩, step3146⟩, step3147⟩, True.intro⟩, step3148⟩, step3149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1682 : Forces 15 137 9 [1,6,0,8,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(120,p 0x75d396a3abaaaa2414834618830c2),(34,p 0x75d396a3abaaaa2394834518828c2),(343,p 0x75d396a32baaaa2394834518828c2),(188,p 0x75d396a2eaaaaa2394834518828c2),(240,p 0x75d396a2eaaa89e31482c418820c2),(188,p 0x7572d6a2aaa279a294824418820c2),(103,p 0x1cc61344f34529418c6)] ?_
  decide +kernel

end Pure15L137
