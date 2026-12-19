import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7186 : Forces 15 137 11 [1,6,8,0,0,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7187 : Forces 15 137 11 [1,6,8,10,0,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 101 [(2,p 0x1d75d39492e5a0e5511ca40e51872883942),(4,p 0x1d7572d492a520e44f18a40a51852882942),(3,p 0x3aeae5a9254941c89e3148),(4,p 0x3aeae5a9254941c89e2948),(1,p 0x3acae52924c841c79a2948),(1,p 0x3acae529244841c7962948),(1,p 0xeaea94a49121071e294a)] ?_
  decide +kernel

theorem step16103 : Forces 15 137 12 [1,6,8,0,10,0,4,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16104 : Forces 15 137 12 [1,6,8,11,10,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16105 : Forces 15 137 12 [1,6,8,0,10,11,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16106 : Forces 15 137 12 [1,6,8,0,10,0,4,11,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step27920 : Forces 15 137 13 [1,6,8,0,10,0,4,0,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27921 : Forces 15 137 13 [1,6,8,12,10,0,4,0,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step27922 : Forces 15 137 13 [1,6,8,0,10,12,4,0,9,11,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step27923 : Forces 15 137 13 [1,6,8,0,10,0,4,12,9,11,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step27924 : Forces 15 137 13 [1,6,8,0,10,0,4,0,9,11,12,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x74e62c731439892e5a0e54931478e41862083102),(209,p 0x74e62c731439892e5a0e54931478e41852082902),(416,p 0x74e62c731439892e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step27925 : Forces 15 137 13 [1,6,8,0,10,0,4,0,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16107 : Forces 15 137 12 [1,6,8,0,10,0,4,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27921⟩, True.intro⟩, step27922⟩, True.intro⟩, step27923⟩, True.intro⟩, True.intro⟩, step27924⟩, step27925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27926 : Forces 15 137 13 [1,6,8,0,10,0,4,0,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27927 : Forces 15 137 13 [1,6,8,12,10,0,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27928 : Forces 15 137 13 [1,6,8,0,10,12,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 9996 [(450,p 0x74e62ce9ca4972d0714830941478e41862083102),(721,p 0x3a73165cb524992838841858841842082102),(90,p 0x398c2e52924c941c2108),(90,p 0x294a22420e)] ?_
  decide +kernel

theorem step27929 : Forces 15 137 13 [1,6,8,0,10,0,4,12,9,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x74e62cb96a48a520528e4c831458a41842082102),(834,p 0x3a73165cb524529044731458a41842082102)] ?_
  decide +kernel

theorem step34958 : Forces 15 137 14 [1,6,8,0,10,0,4,0,9,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step34959 : Forces 15 137 14 [1,6,8,13,10,0,4,0,9,12,11,0,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step34960 : Forces 15 137 14 [1,6,8,0,10,13,4,0,9,12,11,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step34961 : Forces 15 137 14 [1,6,8,0,10,0,4,13,9,12,11,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34962 : Forces 15 137 14 [1,6,8,0,10,0,4,0,9,12,11,13,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step27930 : Forces 15 137 13 [1,6,8,0,10,0,4,0,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step34958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34959⟩, True.intro⟩, step34960⟩, True.intro⟩, step34961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27931 : Forces 15 137 13 [1,6,8,0,10,0,4,0,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16108 : Forces 15 137 12 [1,6,8,0,10,0,4,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27927⟩, True.intro⟩, step27928⟩, True.intro⟩, step27929⟩, True.intro⟩, step27930⟩, True.intro⟩, step27931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16109 : Forces 15 137 12 [1,6,8,0,10,0,4,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7188 : Forces 15 137 11 [1,6,8,0,10,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16104⟩, True.intro⟩, step16105⟩, True.intro⟩, step16106⟩, True.intro⟩, step16107⟩, step16108⟩, step16109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7189 : Forces 15 137 11 [1,6,8,0,0,10,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step7190 : Forces 15 137 11 [1,6,8,0,0,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step16110 : Forces 15 137 12 [1,6,8,0,0,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step16111 : Forces 15 137 12 [1,6,8,11,0,0,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step27932 : Forces 15 137 13 [1,6,8,0,11,0,4,0,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27933 : Forces 15 137 13 [1,6,8,12,11,0,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step27934 : Forces 15 137 13 [1,6,8,0,11,12,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step27935 : Forces 15 137 13 [1,6,8,0,11,0,4,12,9,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step27936 : Forces 15 137 13 [1,6,8,0,11,0,4,0,9,10,12,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x74e62c731439892e5a0e54931478e41862083102),(209,p 0x74e62c731439892e5a0e54931478e41852082902),(416,p 0x74e62c731439892e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step27937 : Forces 15 137 13 [1,6,8,0,11,0,4,0,9,10,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16112 : Forces 15 137 12 [1,6,8,0,11,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step27932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27933⟩, True.intro⟩, step27934⟩, True.intro⟩, step27935⟩, True.intro⟩, True.intro⟩, step27936⟩, step27937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16113 : Forces 15 137 12 [1,6,8,0,0,11,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16114 : Forces 15 137 12 [1,6,8,0,0,0,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16115 : Forces 15 137 12 [1,6,8,0,0,0,4,0,9,10,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16116 : Forces 15 137 12 [1,6,8,0,0,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7191 : Forces 15 137 11 [1,6,8,0,0,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16111⟩, step16112⟩, step16113⟩, True.intro⟩, step16114⟩, True.intro⟩, True.intro⟩, step16115⟩, step16116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7192 : Forces 15 137 11 [1,6,8,0,0,0,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7193 : Forces 15 137 11 [1,6,8,0,0,0,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2957 : Forces 15 137 10 [1,6,8,0,0,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7187⟩, step7188⟩, step7189⟩, True.intro⟩, step7190⟩, True.intro⟩, step7191⟩, step7192⟩, step7193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7194 : Forces 15 137 11 [1,6,8,0,0,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step7195 : Forces 15 137 11 [1,6,8,10,0,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(238,p 0x1d74e5a8eae5a0e5511ca40e51872883942),(476,p 0x1d74e5a8baa520e4cf1ca40c51852882942),(476,p 0x3ab96b5154c941c7962948),(477,p 0xeae5ad455121071e294a)] ?_
  decide +kernel

theorem step16117 : Forces 15 137 12 [1,6,8,0,10,0,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16118 : Forces 15 137 12 [1,6,8,11,10,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16119 : Forces 15 137 12 [1,6,8,0,10,11,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16120 : Forces 15 137 12 [1,6,8,0,10,0,4,11,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step27938 : Forces 15 137 13 [1,6,8,0,10,0,4,0,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27939 : Forces 15 137 13 [1,6,8,12,10,0,4,0,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step27940 : Forces 15 137 13 [1,6,8,0,10,12,4,0,11,9,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step27941 : Forces 15 137 13 [1,6,8,0,10,0,4,12,11,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step27942 : Forces 15 137 13 [1,6,8,0,10,0,4,0,11,9,12,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x74e62c731439892e5a0e54931478e41862083102),(209,p 0x74e62c731439892e5a0e54931478e41852082902),(416,p 0x74e62c731439892e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step27943 : Forces 15 137 13 [1,6,8,0,10,0,4,0,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16121 : Forces 15 137 12 [1,6,8,0,10,0,4,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27939⟩, True.intro⟩, step27940⟩, True.intro⟩, step27941⟩, True.intro⟩, True.intro⟩, step27942⟩, step27943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16122 : Forces 15 137 12 [1,6,8,0,10,0,4,0,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16123 : Forces 15 137 12 [1,6,8,0,10,0,4,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7196 : Forces 15 137 11 [1,6,8,0,10,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16118⟩, True.intro⟩, step16119⟩, True.intro⟩, step16120⟩, step16121⟩, True.intro⟩, step16122⟩, step16123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7197 : Forces 15 137 11 [1,6,8,0,0,10,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step7198 : Forces 15 137 11 [1,6,8,0,0,0,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step16124 : Forces 15 137 12 [1,6,8,0,0,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step16125 : Forces 15 137 12 [1,6,8,11,0,0,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step27944 : Forces 15 137 13 [1,6,8,0,11,0,4,0,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27945 : Forces 15 137 13 [1,6,8,12,11,0,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step27946 : Forces 15 137 13 [1,6,8,0,11,12,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step27947 : Forces 15 137 13 [1,6,8,0,11,0,4,12,10,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step27948 : Forces 15 137 13 [1,6,8,0,11,0,4,0,10,9,12,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x74e62c731439892e5a0e54931478e41862083102),(209,p 0x74e62c731439892e5a0e54931478e41852082902),(416,p 0x74e62c731439892e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step27949 : Forces 15 137 13 [1,6,8,0,11,0,4,0,10,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16126 : Forces 15 137 12 [1,6,8,0,11,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27945⟩, True.intro⟩, step27946⟩, True.intro⟩, step27947⟩, True.intro⟩, True.intro⟩, step27948⟩, step27949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16127 : Forces 15 137 12 [1,6,8,0,0,11,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16128 : Forces 15 137 12 [1,6,8,0,0,0,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16129 : Forces 15 137 12 [1,6,8,0,0,0,4,0,10,9,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16130 : Forces 15 137 12 [1,6,8,0,0,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7199 : Forces 15 137 11 [1,6,8,0,0,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16125⟩, step16126⟩, step16127⟩, True.intro⟩, step16128⟩, True.intro⟩, True.intro⟩, step16129⟩, step16130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16131 : Forces 15 137 12 [1,6,8,0,0,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c9a278c41852082902),(2,p 0xe9cc59754941c89e68841842082102),(2,p 0x1cc6154c841c79a2108)] ?_
  decide +kernel

theorem step16132 : Forces 15 137 12 [1,6,8,11,0,0,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step16133 : Forces 15 137 12 [1,6,8,0,11,0,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16134 : Forces 15 137 12 [1,6,8,0,0,11,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16135 : Forces 15 137 12 [1,6,8,0,0,0,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16136 : Forces 15 137 12 [1,6,8,0,0,0,4,0,11,9,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16137 : Forces 15 137 12 [1,6,8,0,0,0,4,0,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7200 : Forces 15 137 11 [1,6,8,0,0,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step16131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16132⟩, step16133⟩, step16134⟩, True.intro⟩, step16135⟩, step16136⟩, True.intro⟩, True.intro⟩, step16137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7201 : Forces 15 137 11 [1,6,8,0,0,0,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2958 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7195⟩, step7196⟩, step7197⟩, True.intro⟩, step7198⟩, step7199⟩, True.intro⟩, step7200⟩, step7201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7202 : Forces 15 137 11 [1,6,8,0,0,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c9a278c41852082902),(2,p 0x3a73165d754941c89e68841842082102),(2,p 0x73185554c841c79a2108)] ?_
  decide +kernel

theorem step7203 : Forces 15 137 11 [1,6,8,10,0,0,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4d11ca40c51852882942),(1,p 0x3a73165d754941c89e3148)] ?_
  decide +kernel

theorem step16138 : Forces 15 137 12 [1,6,8,0,10,0,4,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step16139 : Forces 15 137 12 [1,6,8,11,10,0,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step16140 : Forces 15 137 12 [1,6,8,0,10,11,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16141 : Forces 15 137 12 [1,6,8,0,10,0,4,11,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step27950 : Forces 15 137 13 [1,6,8,0,10,0,4,0,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27951 : Forces 15 137 13 [1,6,8,12,10,0,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27952 : Forces 15 137 13 [1,6,8,0,10,12,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 9996 [(450,p 0x74e62ce9ca4972d0714830941478e41862083102),(721,p 0x3a73165cb524992838841858841842082102),(90,p 0x398c2e52924c941c2108),(90,p 0x294a22420e)] ?_
  decide +kernel

theorem step27953 : Forces 15 137 13 [1,6,8,0,10,0,4,12,11,0,9,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x74e62ce96a48b5205a8e4c931478c41852082902),(290,p 0x74e62ce96a48b520528e4c831468a41852082902),(289,p 0x3a73165cb524529044731458a41842082102),(290,p 0x74e62cb94a4911cc5162106)] ?_
  decide +kernel

theorem step34963 : Forces 15 137 14 [1,6,8,0,10,0,4,0,11,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step34964 : Forces 15 137 14 [1,6,8,13,10,0,4,0,11,12,9,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step34965 : Forces 15 137 14 [1,6,8,0,10,13,4,0,11,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step34966 : Forces 15 137 14 [1,6,8,0,10,0,4,13,11,12,9,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34967 : Forces 15 137 14 [1,6,8,0,10,0,4,0,11,12,9,13,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step27954 : Forces 15 137 13 [1,6,8,0,10,0,4,0,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step34963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34964⟩, True.intro⟩, step34965⟩, True.intro⟩, step34966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27955 : Forces 15 137 13 [1,6,8,0,10,0,4,0,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16142 : Forces 15 137 12 [1,6,8,0,10,0,4,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27951⟩, True.intro⟩, step27952⟩, True.intro⟩, step27953⟩, True.intro⟩, step27954⟩, True.intro⟩, step27955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27956 : Forces 15 137 13 [1,6,8,0,10,0,4,0,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628cae520e4c831478c41852082902),(2,p 0x74e62cbaa4a0e44731468841842082102),(2,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step27957 : Forces 15 137 13 [1,6,8,12,10,0,4,0,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step27958 : Forces 15 137 13 [1,6,8,0,10,12,4,0,0,11,9,0,3,2] [] Required := by
  refine priced 10006 [(455,p 0x74e62c73147572d0714830941478e41862083102),(151,p 0x74e62c73145d7290712830841478a41852082902),(152,p 0x74e62c73145d5290712830841478a41852082902),(606,p 0x1cc61344841c2108)] ?_
  decide +kernel

theorem step27959 : Forces 15 137 13 [1,6,8,0,10,0,4,12,0,11,9,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73145cb4a0524e4c831478a41852082902),(351,p 0x74e62c73145cb4a0524e4c831468a41852082902),(351,p 0x74e62c73145ca4a0524e4c831468a41852082902),(175,p 0xe6304a523c63142108),(702,p 0x94a4318c)] ?_
  decide +kernel

theorem step27960 : Forces 15 137 13 [1,6,8,0,10,0,4,0,12,11,9,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x74e62c731439892e5a0e54931478e41862083102),(209,p 0x74e62c731439892e5a0e54931478e41852082902),(416,p 0x74e62c731439892e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step27961 : Forces 15 137 13 [1,6,8,0,10,0,4,0,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step16143 : Forces 15 137 12 [1,6,8,0,10,0,4,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step27956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27957⟩, True.intro⟩, step27958⟩, True.intro⟩, step27959⟩, step27960⟩, True.intro⟩, True.intro⟩, step27961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16144 : Forces 15 137 12 [1,6,8,0,10,0,4,0,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7204 : Forces 15 137 11 [1,6,8,0,10,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step16138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16139⟩, True.intro⟩, step16140⟩, True.intro⟩, step16141⟩, step16142⟩, step16143⟩, True.intro⟩, step16144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7205 : Forces 15 137 11 [1,6,8,0,0,10,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step7206 : Forces 15 137 11 [1,6,8,0,0,0,4,10,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step7207 : Forces 15 137 11 [1,6,8,0,0,0,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step16145 : Forces 15 137 12 [1,6,8,0,0,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c9a278c41852082902),(2,p 0xe9cc59754941c89e68841842082102),(2,p 0x1cc6154c841c79a2108)] ?_
  decide +kernel

theorem step16146 : Forces 15 137 12 [1,6,8,11,0,0,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step16147 : Forces 15 137 12 [1,6,8,0,11,0,4,0,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16148 : Forces 15 137 12 [1,6,8,0,0,11,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step16149 : Forces 15 137 12 [1,6,8,0,0,0,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16150 : Forces 15 137 12 [1,6,8,0,0,0,4,0,11,10,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16151 : Forces 15 137 12 [1,6,8,0,0,0,4,0,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step7208 : Forces 15 137 11 [1,6,8,0,0,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step16145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16146⟩, step16147⟩, step16148⟩, True.intro⟩, step16149⟩, step16150⟩, True.intro⟩, True.intro⟩, step16151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7209 : Forces 15 137 11 [1,6,8,0,0,0,4,0,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2959 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step7202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7203⟩, step7204⟩, step7205⟩, True.intro⟩, step7206⟩, step7207⟩, step7208⟩, True.intro⟩, step7209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2960 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1647 : Forces 15 137 9 [1,6,0,8,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x75d75754a41c99e39482c518828c2),(312,p 0x75d6d754a41c99e39482c518828c2),(313,p 0x75d6d754a41c99e39482c418820c2),(312,p 0x75d65754a41c99e39482c418820c2)] ?_
  decide +kernel

end Pure15L137
