import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1905 : Forces 13 101 6 [1,0,0,0,0,2,0,3,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step11959 : Forces 13 101 8 [1,5,0,0,0,2,0,3,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11960 : Forces 13 101 8 [1,5,7,0,0,2,0,3,0,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941528e62278c41862083102),(666,p 0x32caa4a504483986922106)] ?_
  decide +kernel

theorem step11961 : Forces 13 101 8 [1,5,0,7,0,2,0,3,0,0,0,4] [] Required := by
  refine priced 10002 [(463,p 0xcb2c98941728e622414834618830c2),(463,p 0xcb2b94941320e61e314824418820c2),(93,p 0xcb2b94941120e61e314824418820c2),(92,p 0xcb2b94941120e61a314824418820c2),(93,p 0xcb2a92941120e61a314824418820c2),(185,p 0x2e5294)] ?_
  decide +kernel

theorem step11962 : Forces 13 101 8 [1,5,0,0,7,2,0,3,0,0,0,4] [] Required := by
  refine priced 9997 [(476,p 0xcb2c98941728e614729134618830c2),(238,p 0xcb2c98941524e612729134618830c2),(1429,p 0x64a52818c6)] ?_
  decide +kernel

theorem step11963 : Forces 13 101 8 [1,5,0,0,0,2,7,3,0,0,0,4] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step11964 : Forces 13 101 8 [1,5,0,0,0,2,0,3,7,0,0,4] [] Required := by
  refine priced 8 [(1,p 0xcb262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step26312 : Forces 13 101 9 [1,5,0,0,0,2,0,3,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26313 : Forces 13 101 9 [1,5,8,0,0,2,0,3,0,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941528e62278c41862083102),(666,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step26314 : Forces 13 101 9 [1,5,0,8,0,2,0,3,0,7,0,4] [] Required := by
  refine priced 10000 [(208,p 0x64c5a8c98941928e622414834518828c2),(417,p 0x64c5a8c98941524e622414834518828c2),(625,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step26315 : Forces 13 101 9 [1,5,0,0,8,2,0,3,0,7,0,4] [] Required := by
  refine priced 9999 [(143,p 0x64c5a8c98941528e612729134618830c2),(428,p 0x64c5a8c98941528e612728f34618830c2),(143,p 0x64c5a8c98941524e612728f34618830c2),(286,p 0x64c5a8a92941120e60e728b1c318818c2),(571,p 0xb5ac18c6),(2572,p 0x5ad6)] ?_
  decide +kernel

theorem step26316 : Forces 13 101 9 [1,5,0,0,0,2,8,3,0,7,0,4] [] Required := by
  refine priced 10003 [(194,p 0x64c5a8c98940c49c624c55134618830c2),(310,p 0x64c5a8c96940a49c524c44d24418820c2),(775,p 0x19316a2a4a503cd24418820c2),(388,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step26317 : Forces 13 101 9 [1,5,0,0,0,2,0,3,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57622 : Forces 13 101 10 [1,5,0,0,0,2,0,3,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57623 : Forces 13 101 10 [1,5,9,0,0,2,0,3,0,7,8,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57624 : Forces 13 101 10 [1,5,0,9,0,2,0,3,0,7,8,4] [] Required := by
  refine priced 10002 [(500,p 0xc9894172ce622414834618830c2),(333,p 0xb94941120e61e314824418820c2),(334,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step57625 : Forces 13 101 10 [1,5,0,0,9,2,0,3,0,7,8,4] [] Required := by
  refine priced 41 [(1,p 0xc98941528e612729134618830c2),(2,p 0xc98941528e612728f34618830c2),(1,p 0x4c94a089073091c318818c2)] ?_
  decide +kernel

theorem step57626 : Forces 13 101 10 [1,5,0,0,0,2,9,3,0,7,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step57627 : Forces 13 101 10 [1,5,0,0,0,2,0,3,9,7,8,4] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step26318 : Forces 13 101 9 [1,5,0,0,0,2,0,3,0,7,8,4] [] Required := by
  refine splitGap ?_ step57622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57623⟩, step57624⟩, step57625⟩, True.intro⟩, step57626⟩, True.intro⟩, step57627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11965 : Forces 13 101 8 [1,5,0,0,0,2,0,3,0,7,0,4] [] Required := by
  refine splitGap ?_ step26312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26313⟩, step26314⟩, step26315⟩, True.intro⟩, step26316⟩, True.intro⟩, step26317⟩, True.intro⟩, step26318⟩, True.intro⟩
  decide +kernel

theorem step26319 : Forces 13 101 9 [1,5,0,0,0,2,0,3,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57628 : Forces 13 101 10 [1,5,8,0,0,2,0,3,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step57629 : Forces 13 101 10 [1,5,8,9,0,2,0,3,0,0,7,4] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step57630 : Forces 13 101 10 [1,5,8,0,9,2,0,3,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57631 : Forces 13 101 10 [1,5,8,0,0,2,9,3,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57632 : Forces 13 101 10 [1,5,8,0,0,2,0,3,9,0,7,4] [] Required := by
  refine priced 10002 [(435,p 0x19314918a41528e62668c41862083102),(435,p 0x19314918a41324e62268a41842082102),(217,p 0x192d4914a41324e62268841842082102)] ?_
  decide +kernel

theorem step57633 : Forces 13 101 10 [1,5,8,0,0,2,0,3,0,9,7,4] [] Required := by
  refine priced 16 [(1,p 0xc98941324e62268c41862083102),(2,p 0x2a4a504483986922106)] ?_
  decide +kernel

theorem step26320 : Forces 13 101 9 [1,5,8,0,0,2,0,3,0,0,7,4] [] Required := by
  refine splitGap ?_ step57628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57629⟩, step57630⟩, True.intro⟩, step57631⟩, True.intro⟩, step57632⟩, step57633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57634 : Forces 13 101 10 [1,5,0,8,0,2,0,3,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57635 : Forces 13 101 10 [1,5,9,8,0,2,0,3,0,0,7,4] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step57636 : Forces 13 101 10 [1,5,0,8,9,2,0,3,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57637 : Forces 13 101 10 [1,5,0,8,0,2,9,3,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57638 : Forces 13 101 10 [1,5,0,8,0,2,0,3,9,0,7,4] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(370,p 0x19314916a41324e61e314824418820c2),(185,p 0xc96a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step109799 : Forces 13 101 11 [1,5,0,8,0,2,0,3,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109800 : Forces 13 101 11 [1,5,10,8,0,2,0,3,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109801 : Forces 13 101 11 [1,5,0,8,10,2,0,3,0,9,7,4] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step109802 : Forces 13 101 11 [1,5,0,8,0,2,10,3,0,9,7,4] [] Required := by
  refine priced 9997 [(83,p 0x64c4a0624e312626494844818840c2),(306,p 0x64c4a0624e312626414834618830c2),(83,p 0x64c4a05a4e2d2626414834618830c2),(278,p 0x1325281a294824318818c2),(472,p 0x4c94a0314a24318818c2),(278,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109803 : Forces 13 101 11 [1,5,0,8,0,2,0,3,10,9,7,4] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step57639 : Forces 13 101 10 [1,5,0,8,0,2,0,3,0,9,7,4] [] Required := by
  refine splitGap ?_ step109799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109800⟩, True.intro⟩, step109801⟩, True.intro⟩, step109802⟩, True.intro⟩, step109803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26321 : Forces 13 101 9 [1,5,0,8,0,2,0,3,0,0,7,4] [] Required := by
  refine splitGap ?_ step57634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57635⟩, True.intro⟩, step57636⟩, True.intro⟩, step57637⟩, True.intro⟩, step57638⟩, step57639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26322 : Forces 13 101 9 [1,5,0,0,8,2,0,3,0,0,7,4] [] Required := by
  refine priced 10000 [(638,p 0x32c98941528e612729134618830c2),(107,p 0x32c98941324e610728d34418820c2),(212,p 0x195494a089073091c318818c2),(852,p 0xa52818c6)] ?_
  decide +kernel

theorem step26323 : Forces 13 101 9 [1,5,0,0,0,2,8,3,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step26324 : Forces 13 101 9 [1,5,0,0,0,2,0,3,8,0,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step57640 : Forces 13 101 10 [1,5,0,0,0,2,0,3,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57641 : Forces 13 101 10 [1,5,9,0,0,2,0,3,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109804 : Forces 13 101 11 [1,5,0,9,0,2,0,3,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109805 : Forces 13 101 11 [1,5,10,9,0,2,0,3,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step109806 : Forces 13 101 11 [1,5,0,9,10,2,0,3,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step109807 : Forces 13 101 11 [1,5,0,9,0,2,10,3,0,8,7,4] [] Required := by
  refine collision 5 8 9 11 15 ?_
  decide +kernel

theorem step109808 : Forces 13 101 11 [1,5,0,9,0,2,0,3,10,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57642 : Forces 13 101 10 [1,5,0,9,0,2,0,3,0,8,7,4] [] Required := by
  refine splitGap ?_ step109804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109805⟩, True.intro⟩, step109806⟩, True.intro⟩, step109807⟩, True.intro⟩, step109808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57643 : Forces 13 101 10 [1,5,0,0,9,2,0,3,0,8,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57644 : Forces 13 101 10 [1,5,0,0,0,2,9,3,0,8,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57645 : Forces 13 101 10 [1,5,0,0,0,2,0,3,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26325 : Forces 13 101 9 [1,5,0,0,0,2,0,3,0,8,7,4] [] Required := by
  refine splitGap ?_ step57640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57641⟩, step57642⟩, step57643⟩, True.intro⟩, step57644⟩, True.intro⟩, step57645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11966 : Forces 13 101 8 [1,5,0,0,0,2,0,3,0,0,7,4] [] Required := by
  refine splitGap ?_ step26319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26320⟩, step26321⟩, step26322⟩, True.intro⟩, step26323⟩, True.intro⟩, step26324⟩, step26325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5148 : Forces 13 101 7 [1,5,0,0,0,2,0,3,0,0,0,4] [] Required := by
  refine splitGap ?_ step11959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11960⟩, step11961⟩, step11962⟩, True.intro⟩, step11963⟩, True.intro⟩, step11964⟩, step11965⟩, step11966⟩, True.intro⟩
  decide +kernel

theorem step1906 : Forces 13 101 6 [1,5,0,0,0,2,0,3,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step5148
  decide +kernel

theorem step1907 : Forces 13 101 6 [1,0,5,0,0,2,0,3,0,0,0,4] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step1908 : Forces 13 101 6 [1,0,0,5,0,2,0,3,0,0,0,4] [] Required := by
  refine priced 10000 [(287,p 0x1965931282a51cc44829069a3082),(17,p 0x1965931282a49cc44829069a3082),(287,p 0x1965931282a49cc4482906922082),(169,p 0x1965931282649cc3c62904922082),(507,p 0x1965525282241cc3462904922082),(253,p 0x17294a0a1082),(338,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1909 : Forces 13 101 6 [1,0,0,0,5,2,0,3,0,0,0,4] [] Required := by
  refine priced 9998 [(588,p 0x1965931282a49cc24e51e69a3082),(294,p 0x1965729282241cc20e51a58e1882),(294,p 0x1965729282241cc20e51a38e1882),(589,p 0x64a52838a1082),(196,p 0x316b0a1082),(196,p 0xc5ac1084)] ?_
  decide +kernel

theorem step1910 : Forces 13 101 6 [1,0,0,0,0,2,5,3,0,0,0,4] [] Required := by
  refine priced 10002 [(484,p 0x1965931281893894988a25962882),(403,p 0xcb2a94940949c8965922082),(565,p 0xcb2992940949c69648e1882),(483,p 0x64a52859238a1082),(81,p 0xc5ac59238a1082),(161,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1911 : Forces 13 101 6 [1,0,0,0,0,2,0,3,5,0,0,4] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905ca3989a669a3082),(148,p 0x1964c524629054939899a6962882),(297,p 0x1964c524629054939889a5962882),(148,p 0x1964c52462904c939889a5962882),(370,p 0x1964c52462904c939889a5922082),(222,p 0x18b58739c59238e1882),(371,p 0x18b58739c59238a1082),(222,p 0x62d610840a1082)] ?_
  decide +kernel

theorem step1912 : Forces 13 101 6 [1,0,0,0,0,2,0,3,0,5,0,4] [] Required := by
  refine priced 4 [(1,p 0x19316a2a525044839869a48e1882)] ?_
  decide +kernel

theorem step5149 : Forces 13 101 7 [1,0,0,0,0,2,0,3,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step26326 : Forces 13 101 9 [1,6,0,0,0,2,0,3,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109809 : Forces 13 101 11 [1,6,8,0,0,2,0,3,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step109810 : Forces 13 101 11 [1,6,8,10,0,2,0,3,0,0,5,4] [] Required := by
  refine priced 10002 [(345,p 0x1964c4a0992731118a40c51862883142),(517,p 0x32b94941324e61a3148),(862,p 0x32a92941120e61a3148),(173,p 0xba64a50448398314a)] ?_
  decide +kernel

theorem step176627 : Forces 13 101 12 [1,6,8,0,10,2,0,3,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176628 : Forces 13 101 12 [1,6,8,11,10,2,0,3,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176629 : Forces 13 101 12 [1,6,8,0,10,2,11,3,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step176630 : Forces 13 101 12 [1,6,8,0,10,2,0,3,11,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step176631 : Forces 13 101 12 [1,6,8,0,10,2,0,3,0,11,5,4] [] Required := by
  refine priced 9999 [(714,p 0x64c4a0992730839468c41862083102),(1429,p 0x264a504473982108)] ?_
  decide +kernel

theorem step109811 : Forces 13 101 11 [1,6,8,0,10,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step176627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176628⟩, True.intro⟩, True.intro⟩, step176629⟩, True.intro⟩, step176630⟩, step176631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109812 : Forces 13 101 11 [1,6,8,0,0,2,10,3,0,0,5,4] [] Required := by
  refine collision 0 3 5 8 15 ?_
  decide +kernel

theorem step109813 : Forces 13 101 11 [1,6,8,0,0,2,0,3,10,0,5,4] [] Required := by
  refine priced 40 [(1,p 0x19314918a41324e62268c41862083102),(3,p 0x19314918a41324e62268c41842082102),(2,p 0x5a944483986922106)] ?_
  decide +kernel

theorem step109814 : Forces 13 101 11 [1,6,8,0,0,2,0,3,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57646 : Forces 13 101 10 [1,6,8,0,0,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step109809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109810⟩, step109811⟩, True.intro⟩, step109812⟩, True.intro⟩, step109813⟩, step109814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26327 : Forces 13 101 9 [1,6,8,0,0,2,0,3,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step57646
  decide +kernel

theorem step109815 : Forces 13 101 11 [1,6,0,8,0,2,0,3,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109816 : Forces 13 101 11 [1,6,10,8,0,2,0,3,0,0,5,4] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step109817 : Forces 13 101 11 [1,6,0,8,10,2,0,3,0,0,5,4] [] Required := by
  refine priced 5000 [(91,p 0x1964c4a0c98730a39449c83c618830c2),(318,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step109818 : Forces 13 101 11 [1,6,0,8,0,2,10,3,0,0,5,4] [] Required := by
  refine priced 9998 [(83,p 0x1964c4a0624e312626494844818840c2),(306,p 0x1964c4a0624e312626414834618830c2),(83,p 0x1964c4a05a4e2d2626414834618830c2),(278,p 0x65325281a294824318818c2),(472,p 0x194c94a0314a24318818c2),(278,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109819 : Forces 13 101 11 [1,6,0,8,0,2,0,3,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step176632 : Forces 13 101 12 [1,6,0,8,0,2,0,3,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176633 : Forces 13 101 12 [1,6,11,8,0,2,0,3,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step176634 : Forces 13 101 12 [1,6,0,8,11,2,0,3,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step176635 : Forces 13 101 12 [1,6,0,8,0,2,11,3,0,10,5,4] [] Required := by
  refine priced 10000 [(476,p 0x64c4a0624e31262641483c618830c2),(238,p 0x1325281a314824318818c2),(715,p 0x4c94a0314a24318818c2)] ?_
  decide +kernel

theorem step176636 : Forces 13 101 12 [1,6,0,8,0,2,0,3,11,10,5,4] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step109820 : Forces 13 101 11 [1,6,0,8,0,2,0,3,0,10,5,4] [] Required := by
  refine splitGap ?_ step176632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176633⟩, True.intro⟩, step176634⟩, True.intro⟩, step176635⟩, True.intro⟩, step176636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57647 : Forces 13 101 10 [1,6,0,8,0,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step109815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109816⟩, True.intro⟩, step109817⟩, True.intro⟩, step109818⟩, True.intro⟩, step109819⟩, step109820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26328 : Forces 13 101 9 [1,6,0,8,0,2,0,3,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step57647
  decide +kernel

theorem step26329 : Forces 13 101 9 [1,6,0,0,8,2,0,3,0,0,5,4] [] Required := by
  refine priced 9997 [(714,p 0x32c98941728e612729134618830c2),(1429,p 0xa52818c6)] ?_
  decide +kernel

theorem step26330 : Forces 13 101 9 [1,6,0,0,0,2,8,3,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26331 : Forces 13 101 9 [1,6,0,0,0,2,0,3,8,0,5,4] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(539,p 0x3262922d482649cc3cd24418820c2),(49,p 0x325a9229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step109821 : Forces 13 101 11 [1,6,0,0,0,2,0,3,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109822 : Forces 13 101 11 [1,6,10,0,0,2,0,3,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176637 : Forces 13 101 12 [1,6,0,10,0,2,0,3,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176638 : Forces 13 101 12 [1,6,11,10,0,2,0,3,0,8,5,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step176639 : Forces 13 101 12 [1,6,0,10,11,2,0,3,0,8,5,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176640 : Forces 13 101 12 [1,6,0,10,0,2,11,3,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176641 : Forces 13 101 12 [1,6,0,10,0,2,0,3,11,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109823 : Forces 13 101 11 [1,6,0,10,0,2,0,3,0,8,5,4] [] Required := by
  refine splitGap ?_ step176637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176638⟩, True.intro⟩, step176639⟩, True.intro⟩, step176640⟩, True.intro⟩, step176641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176642 : Forces 13 101 12 [1,6,0,0,10,2,0,3,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step176643 : Forces 13 101 12 [1,6,11,0,10,2,0,3,0,8,5,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step176644 : Forces 13 101 12 [1,6,0,11,10,2,0,3,0,8,5,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step176645 : Forces 13 101 12 [1,6,0,0,10,2,11,3,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176646 : Forces 13 101 12 [1,6,0,0,10,2,0,3,11,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step109824 : Forces 13 101 11 [1,6,0,0,10,2,0,3,0,8,5,4] [] Required := by
  refine splitGap ?_ step176642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176643⟩, step176644⟩, True.intro⟩, True.intro⟩, step176645⟩, True.intro⟩, step176646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109825 : Forces 13 101 11 [1,6,0,0,0,2,10,3,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step109826 : Forces 13 101 11 [1,6,0,0,0,2,0,3,10,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step57648 : Forces 13 101 10 [1,6,0,0,0,2,0,3,0,8,5,4] [] Required := by
  refine splitGap ?_ step109821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109822⟩, step109823⟩, step109824⟩, True.intro⟩, step109825⟩, True.intro⟩, step109826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26332 : Forces 13 101 9 [1,6,0,0,0,2,0,3,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step57648
  decide +kernel

theorem step11967 : Forces 13 101 8 [1,6,0,0,0,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step26326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26327⟩, step26328⟩, step26329⟩, True.intro⟩, step26330⟩, True.intro⟩, step26331⟩, step26332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5150 : Forces 13 101 7 [1,6,0,0,0,2,0,3,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step11967
  decide +kernel

theorem step5151 : Forces 13 101 7 [1,0,6,0,0,2,0,3,0,0,5,4] [] Required := by
  refine priced 10000 [(345,p 0x65931282649cc44d18831a3082),(517,p 0x6592d282649cc44d1883122082),(172,p 0x65525282241cc34910830e1882),(518,p 0x65325282241cc34910830e1882),(172,p 0x65325281e39cc34910830e1882)] ?_
  decide +kernel

theorem step11968 : Forces 13 101 8 [1,0,0,6,0,2,0,3,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step109827 : Forces 13 101 11 [1,7,0,6,0,2,0,3,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109828 : Forces 13 101 11 [1,7,10,6,0,2,0,3,0,0,5,4] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step109829 : Forces 13 101 11 [1,7,0,6,10,2,0,3,0,0,5,4] [] Required := by
  refine priced 5000 [(91,p 0x1964c4a0c98730a39449c83c618830c2),(318,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step109830 : Forces 13 101 11 [1,7,0,6,0,2,10,3,0,0,5,4] [] Required := by
  refine priced 9998 [(83,p 0x1964c4a0624e312626494844818840c2),(306,p 0x1964c4a0624e312626414834618830c2),(83,p 0x1964c4a05a4e2d2626414834618830c2),(278,p 0x65325281a294824318818c2),(472,p 0x194c94a0314a24318818c2),(278,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109831 : Forces 13 101 11 [1,7,0,6,0,2,0,3,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step176647 : Forces 13 101 12 [1,7,0,6,0,2,0,3,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176648 : Forces 13 101 12 [1,7,11,6,0,2,0,3,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step176649 : Forces 13 101 12 [1,7,0,6,11,2,0,3,0,10,5,4] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step176650 : Forces 13 101 12 [1,7,0,6,0,2,11,3,0,10,5,4] [] Required := by
  refine priced 10000 [(476,p 0x64c4a0624e31262641483c618830c2),(238,p 0x1325281a314824318818c2),(715,p 0x4c94a0314a24318818c2)] ?_
  decide +kernel

theorem step176651 : Forces 13 101 12 [1,7,0,6,0,2,0,3,11,10,5,4] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step109832 : Forces 13 101 11 [1,7,0,6,0,2,0,3,0,10,5,4] [] Required := by
  refine splitGap ?_ step176647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176648⟩, True.intro⟩, step176649⟩, True.intro⟩, step176650⟩, True.intro⟩, step176651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57649 : Forces 13 101 10 [1,7,0,6,0,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step109827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109828⟩, True.intro⟩, step109829⟩, True.intro⟩, step109830⟩, True.intro⟩, step109831⟩, step109832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26333 : Forces 13 101 9 [1,7,0,6,0,2,0,3,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step57649
  decide +kernel

theorem step11969 : Forces 13 101 8 [1,7,0,6,0,2,0,3,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step26333
  decide +kernel

theorem step11970 : Forces 13 101 8 [1,0,7,6,0,2,0,3,0,0,5,4] [] Required := by
  refine priced 10002 [(216,p 0x32c98941728e622414820a31a3082),(719,p 0x32c96941320e61e314818a3122082),(72,p 0x32c94941120e61e314818a3122082),(72,p 0x65325282241cc18a5122082),(396,p 0x5d325282241cc18a5122082),(72,p 0x1725292239cc14a50e1882)] ?_
  decide +kernel

theorem step11971 : Forces 13 101 8 [1,0,0,6,7,2,0,3,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11972 : Forces 13 101 8 [1,0,0,6,0,2,7,3,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step11973 : Forces 13 101 8 [1,0,0,6,0,2,0,3,7,0,5,4] [] Required := by
  refine priced 10004 [(117,p 0x32629231483261cc4c929089e3882),(13,p 0x32629231483261cc4482906962882),(325,p 0x32629231482a49cc4482906962882),(13,p 0x32629231482a49cc4482906922082),(571,p 0x3262922d482649cc3462906922082),(13,p 0x3262922d482649cc3462904922082)] ?_
  decide +kernel

theorem step11974 : Forces 13 101 8 [1,0,0,6,0,2,0,3,0,7,5,4] [] Required := by
  refine priced 10000 [(312,p 0x1931282e51cc4482906962882),(313,p 0x1931282a49cc4482906962882),(312,p 0x1729282241cc3462904922082),(313,p 0x1525282241cc3462904922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step5152 : Forces 13 101 7 [1,0,0,6,0,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step11968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11969⟩, step11970⟩, True.intro⟩, step11971⟩, True.intro⟩, step11972⟩, True.intro⟩, step11973⟩, step11974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5153 : Forces 13 101 7 [1,0,0,0,6,2,0,3,0,0,5,4] [] Required := by
  refine priced 10001 [(426,p 0x65931282a49cc24e52269a3082),(212,p 0x65931282649cc24e51e6962882),(213,p 0x6592d282641cc20e51a58e1882),(213,p 0x65725282241cc20e51a38e1882),(1064,p 0xa52838a1082),(106,p 0xa1082)] ?_
  decide +kernel

theorem step5154 : Forces 13 101 7 [1,0,0,0,0,2,6,3,0,0,5,4] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step5155 : Forces 13 101 7 [1,0,0,0,0,2,0,3,6,0,5,4] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step11975 : Forces 13 101 8 [1,0,0,0,0,2,0,3,0,6,5,4] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step109833 : Forces 13 101 11 [1,7,0,0,0,2,0,3,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109834 : Forces 13 101 11 [1,7,10,0,0,2,0,3,0,6,5,4] [] Required := by
  refine priced 10000 [(714,p 0xc98941120e62268c41842082102),(1429,p 0x2a4a504483986962106)] ?_
  decide +kernel

theorem step264522 : Forces 13 101 13 [1,7,0,10,0,2,0,3,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264523 : Forces 13 101 13 [1,7,12,10,0,2,0,3,0,6,5,4] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step354511 : Forces 13 101 14 [1,7,0,10,12,2,0,3,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354512 : Forces 13 101 14 [1,7,13,10,12,2,0,3,0,6,5,4] [] Required := by
  refine priced 10000 [(714,p 0x32625044839841ca),(1429,p 0x1525282241cc)] ?_
  decide +kernel

theorem step354513 : Forces 13 101 14 [1,7,0,10,12,2,13,3,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step354514 : Forces 13 101 14 [1,7,0,10,12,2,0,3,13,6,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step264524 : Forces 13 101 13 [1,7,0,10,12,2,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step354511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354513⟩, True.intro⟩, step354514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264525 : Forces 13 101 13 [1,7,0,10,0,2,12,3,0,6,5,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step264526 : Forces 13 101 13 [1,7,0,10,0,2,0,3,12,6,5,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step176652 : Forces 13 101 12 [1,7,0,10,0,2,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step264522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264523⟩, True.intro⟩, step264524⟩, True.intro⟩, step264525⟩, True.intro⟩, step264526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109835 : Forces 13 101 11 [1,7,0,10,0,2,0,3,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step176652
  decide +kernel

theorem step109836 : Forces 13 101 11 [1,7,0,0,10,2,0,3,0,6,5,4] [] Required := by
  refine priced 5 [(1,p 0xb94941120e60e728d24318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step109837 : Forces 13 101 11 [1,7,0,0,0,2,10,3,0,6,5,4] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step109838 : Forces 13 101 11 [1,7,0,0,0,2,0,3,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57650 : Forces 13 101 10 [1,7,0,0,0,2,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step109833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109834⟩, step109835⟩, step109836⟩, True.intro⟩, step109837⟩, True.intro⟩, step109838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26334 : Forces 13 101 9 [1,7,0,0,0,2,0,3,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step57650
  decide +kernel

theorem step11976 : Forces 13 101 8 [1,7,0,0,0,2,0,3,0,6,5,4] [] Required := by
  refine advance 0 2 ?_ step26334
  decide +kernel

theorem step11977 : Forces 13 101 8 [1,0,7,0,0,2,0,3,0,6,5,4] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step11978 : Forces 13 101 8 [1,0,0,7,0,2,0,3,0,6,5,4] [] Required := by
  refine priced 9999 [(625,p 0x1931282649cc4482906922082),(625,p 0x1729282241cc3462904922082),(312,p 0x1325282241cc34629048e1882),(625,p 0xa1082)] ?_
  decide +kernel

theorem step11979 : Forces 13 101 8 [1,0,0,0,7,2,0,3,0,6,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11980 : Forces 13 101 8 [1,0,0,0,0,2,7,3,0,6,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step11981 : Forces 13 101 8 [1,0,0,0,0,2,0,3,7,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step5156 : Forces 13 101 7 [1,0,0,0,0,2,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step11975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11976⟩, step11977⟩, step11978⟩, step11979⟩, True.intro⟩, step11980⟩, True.intro⟩, step11981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1913 : Forces 13 101 6 [1,0,0,0,0,2,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step5149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5150⟩, step5151⟩, step5152⟩, step5153⟩, True.intro⟩, step5154⟩, True.intro⟩, step5155⟩, step5156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step582 : Forces 13 101 5 [1,0,0,0,0,2,0,3,0,0,0,4] [] Required := by
  refine splitGap ?_ step1905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1906⟩, step1907⟩, step1908⟩, step1909⟩, True.intro⟩, step1910⟩, True.intro⟩, step1911⟩, step1912⟩, step1913⟩, True.intro⟩
  decide +kernel

end Pure13L101
