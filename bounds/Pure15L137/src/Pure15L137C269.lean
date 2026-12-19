import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2961 : Forces 15 137 10 [1,6,0,0,8,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c990628f34518828c2),(2,p 0x75d5d754941c88e628d24418820c2),(2,p 0x7575554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7210 : Forces 15 137 11 [1,6,9,0,8,0,4,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4c831478c41852082902),(2,p 0x3aeaebaa4a0e44731468841842082102),(2,p 0x3abaaaa6420e3c63142108)] ?_
  decide +kernel

theorem step7211 : Forces 15 137 11 [1,6,9,10,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c99062873103186),(2,p 0x3aeaebaa4a0e4473143188),(2,p 0x1d5d555321071e318a)] ?_
  decide +kernel

theorem step7212 : Forces 15 137 11 [1,6,9,0,8,10,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(431,p 0x1d75d7572d0714830a41488e41872083902),(191,p 0x1d75d5d7290712830941478e41862083102),(239,p 0x3abaa9a2420e),(718,p 0xeaeaa64210),(239,p 0xcaeaa64210)] ?_
  decide +kernel

theorem step7213 : Forces 15 137 11 [1,6,9,0,8,0,4,10,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x1d75d5cb4a05a4e4c931478c41852082902),(362,p 0x1d75d5ca4a0524e4c831478a41852082902),(361,p 0x1d75d5ca4a0524e4c831458a41852082902),(241,p 0x1d7575ca4a0524e4c831458a41842082102),(241,p 0x7595d525281293911cc5162106)] ?_
  decide +kernel

theorem step16152 : Forces 15 137 12 [1,6,9,0,8,0,4,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16153 : Forces 15 137 12 [1,6,9,11,8,0,4,0,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16154 : Forces 15 137 12 [1,6,9,0,8,11,4,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16155 : Forces 15 137 12 [1,6,9,0,8,0,4,11,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step27962 : Forces 15 137 13 [1,6,9,0,8,0,4,0,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27963 : Forces 15 137 13 [1,6,9,12,8,0,4,0,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step27964 : Forces 15 137 13 [1,6,9,0,8,12,4,0,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27965 : Forces 15 137 13 [1,6,9,0,8,0,4,12,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step27966 : Forces 15 137 13 [1,6,9,0,8,0,4,0,10,11,12,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x74e62c731439892e5a0e54931478e41862083102),(209,p 0x74e62c731439892e5a0e54931478e41852082902),(416,p 0x74e62c731439892e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step27967 : Forces 15 137 13 [1,6,9,0,8,0,4,0,10,11,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16156 : Forces 15 137 12 [1,6,9,0,8,0,4,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27963⟩, True.intro⟩, step27964⟩, True.intro⟩, step27965⟩, True.intro⟩, True.intro⟩, step27966⟩, step27967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27968 : Forces 15 137 13 [1,6,9,0,8,0,4,0,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27969 : Forces 15 137 13 [1,6,9,12,8,0,4,0,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27970 : Forces 15 137 13 [1,6,9,0,8,12,4,0,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27971 : Forces 15 137 13 [1,6,9,0,8,0,4,12,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step27972 : Forces 15 137 13 [1,6,9,0,8,0,4,0,10,12,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step27973 : Forces 15 137 13 [1,6,9,0,8,0,4,0,10,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16157 : Forces 15 137 12 [1,6,9,0,8,0,4,0,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27969⟩, True.intro⟩, step27970⟩, True.intro⟩, step27971⟩, True.intro⟩, step27972⟩, True.intro⟩, step27973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16158 : Forces 15 137 12 [1,6,9,0,8,0,4,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7214 : Forces 15 137 11 [1,6,9,0,8,0,4,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16153⟩, True.intro⟩, step16154⟩, True.intro⟩, step16155⟩, True.intro⟩, step16156⟩, step16157⟩, step16158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16159 : Forces 15 137 12 [1,6,9,0,8,0,4,0,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16160 : Forces 15 137 12 [1,6,9,11,8,0,4,0,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16161 : Forces 15 137 12 [1,6,9,0,8,11,4,0,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16162 : Forces 15 137 12 [1,6,9,0,8,0,4,11,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step27974 : Forces 15 137 13 [1,6,9,0,8,0,4,0,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27975 : Forces 15 137 13 [1,6,9,12,8,0,4,0,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step27976 : Forces 15 137 13 [1,6,9,0,8,12,4,0,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27977 : Forces 15 137 13 [1,6,9,0,8,0,4,12,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step27978 : Forces 15 137 13 [1,6,9,0,8,0,4,0,11,10,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step27979 : Forces 15 137 13 [1,6,9,0,8,0,4,0,11,10,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16163 : Forces 15 137 12 [1,6,9,0,8,0,4,0,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step27974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27975⟩, True.intro⟩, step27976⟩, True.intro⟩, step27977⟩, True.intro⟩, True.intro⟩, step27978⟩, step27979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16164 : Forces 15 137 12 [1,6,9,0,8,0,4,0,0,10,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16165 : Forces 15 137 12 [1,6,9,0,8,0,4,0,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7215 : Forces 15 137 11 [1,6,9,0,8,0,4,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16160⟩, True.intro⟩, step16161⟩, True.intro⟩, step16162⟩, step16163⟩, True.intro⟩, step16164⟩, step16165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16166 : Forces 15 137 12 [1,6,9,0,8,0,4,0,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step16167 : Forces 15 137 12 [1,6,9,11,8,0,4,0,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step16168 : Forces 15 137 12 [1,6,9,0,8,11,4,0,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16169 : Forces 15 137 12 [1,6,9,0,8,0,4,11,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step27980 : Forces 15 137 13 [1,6,9,0,8,0,4,0,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27981 : Forces 15 137 13 [1,6,9,12,8,0,4,0,11,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27982 : Forces 15 137 13 [1,6,9,0,8,12,4,0,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27983 : Forces 15 137 13 [1,6,9,0,8,0,4,12,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step27984 : Forces 15 137 13 [1,6,9,0,8,0,4,0,11,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step27985 : Forces 15 137 13 [1,6,9,0,8,0,4,0,11,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16170 : Forces 15 137 12 [1,6,9,0,8,0,4,0,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step27980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27981⟩, True.intro⟩, step27982⟩, True.intro⟩, step27983⟩, True.intro⟩, step27984⟩, True.intro⟩, step27985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16171 : Forces 15 137 12 [1,6,9,0,8,0,4,0,0,11,10,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16172 : Forces 15 137 12 [1,6,9,0,8,0,4,0,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7216 : Forces 15 137 11 [1,6,9,0,8,0,4,0,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16167⟩, True.intro⟩, step16168⟩, True.intro⟩, step16169⟩, step16170⟩, step16171⟩, True.intro⟩, step16172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7217 : Forces 15 137 11 [1,6,9,0,8,0,4,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2962 : Forces 15 137 10 [1,6,9,0,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7211⟩, True.intro⟩, step7212⟩, True.intro⟩, step7213⟩, step7214⟩, step7215⟩, step7216⟩, step7217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2963 : Forces 15 137 10 [1,6,0,9,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(128,p 0x3aebacae520e4c8314418834518828c2),(641,p 0x3aebacae520e4c8314398834518828c2),(128,p 0x3aeb2baa520e4c831439882c518828c2),(129,p 0x3aeaeaaa4a0e44731439882c518828c2),(128,p 0x1ac6154c8420318c),(128,p 0x318c264210)] ?_
  decide +kernel

theorem step2964 : Forces 15 137 10 [1,6,0,0,8,9,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(192,p 0x3aebaeae5a0e29061282913c718838c2),(193,p 0x3aebacae520e250612829134618830c2),(192,p 0x3aebacae520e250612828f34518828c2),(961,p 0xeb2baa990838b1c318818c2)] ?_
  decide +kernel

theorem step2965 : Forces 15 137 10 [1,6,0,0,8,0,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x3aebab96940a49c992628f2c518828c2),(196,p 0x3aebab96940a49c990628f2c518828c2),(196,p 0x3aebab94940a49c990628d2c518828c2),(196,p 0x1d5d54c94a078c62891c318818c2),(197,p 0x75755325280c63091c318818c2)] ?_
  decide +kernel

theorem step7218 : Forces 15 137 11 [1,6,0,0,8,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16173 : Forces 15 137 12 [1,6,10,0,8,0,4,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16174 : Forces 15 137 12 [1,6,10,11,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16175 : Forces 15 137 12 [1,6,10,0,8,11,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0xebae9ca4972d0714830941488e41872083902),(410,p 0xebae9ca497290712830941478e41862083102),(58,p 0x75d5cb524a92838941868a41842082102),(877,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step16176 : Forces 15 137 12 [1,6,10,0,8,0,4,11,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0xebad96a48a520528e4c831458a41852082902),(715,p 0xebab96a48a520528e4c831458a41842082102)] ?_
  decide +kernel

theorem step27986 : Forces 15 137 13 [1,6,10,0,8,0,4,0,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27987 : Forces 15 137 13 [1,6,10,12,8,0,4,0,9,11,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step27988 : Forces 15 137 13 [1,6,10,0,8,12,4,0,9,11,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step27989 : Forces 15 137 13 [1,6,10,0,8,0,4,12,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step27990 : Forces 15 137 13 [1,6,10,0,8,0,4,0,9,11,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step27991 : Forces 15 137 13 [1,6,10,0,8,0,4,0,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16177 : Forces 15 137 12 [1,6,10,0,8,0,4,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27987⟩, True.intro⟩, step27988⟩, True.intro⟩, step27989⟩, True.intro⟩, True.intro⟩, step27990⟩, step27991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27992 : Forces 15 137 13 [1,6,10,0,8,0,4,0,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27993 : Forces 15 137 13 [1,6,10,12,8,0,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27994 : Forces 15 137 13 [1,6,10,0,8,12,4,0,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step27995 : Forces 15 137 13 [1,6,10,0,8,0,4,12,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step27996 : Forces 15 137 13 [1,6,10,0,8,0,4,0,9,12,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step27997 : Forces 15 137 13 [1,6,10,0,8,0,4,0,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16178 : Forces 15 137 12 [1,6,10,0,8,0,4,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27993⟩, True.intro⟩, step27994⟩, True.intro⟩, step27995⟩, True.intro⟩, step27996⟩, True.intro⟩, step27997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16179 : Forces 15 137 12 [1,6,10,0,8,0,4,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7219 : Forces 15 137 11 [1,6,10,0,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16174⟩, True.intro⟩, step16175⟩, True.intro⟩, step16176⟩, True.intro⟩, step16177⟩, step16178⟩, step16179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7220 : Forces 15 137 11 [1,6,0,10,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 49 [(4,p 0x1d75d31492e520e4c8314398834518828c2),(1,p 0x1d75729492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7221 : Forces 15 137 11 [1,6,0,0,8,10,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(460,p 0x1d75d39492e5a0e29061282913c718838c2),(574,p 0xebab94a493250710830b24318818c2),(115,p 0x75d5ca524990838b24318818c2),(115,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7222 : Forces 15 137 11 [1,6,0,0,8,0,4,10,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x1d75d2d4916a40a51c992628f2c518828c2),(323,p 0x1d75d2d4914a40a51c990628d2c518828c2),(322,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step16180 : Forces 15 137 12 [1,6,0,0,8,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27998 : Forces 15 137 13 [1,6,11,0,8,0,4,0,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27999 : Forces 15 137 13 [1,6,11,12,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28000 : Forces 15 137 13 [1,6,11,0,8,12,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step28001 : Forces 15 137 13 [1,6,11,0,8,0,4,12,9,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step28002 : Forces 15 137 13 [1,6,11,0,8,0,4,0,9,10,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28003 : Forces 15 137 13 [1,6,11,0,8,0,4,0,9,10,0,12,3,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step16181 : Forces 15 137 12 [1,6,11,0,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step27998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27999⟩, True.intro⟩, step28000⟩, True.intro⟩, step28001⟩, True.intro⟩, True.intro⟩, step28002⟩, step28003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16182 : Forces 15 137 12 [1,6,0,11,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step16183 : Forces 15 137 12 [1,6,0,0,8,11,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step16184 : Forces 15 137 12 [1,6,0,0,8,0,4,11,9,10,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xeba72d4316916b40b59ca92628f2c518828c2),(476,p 0x3ae9ab50b5a4990628d2c518828c2),(477,p 0x1d2d6b0e630b1c318818c2)] ?_
  decide +kernel

theorem step16185 : Forces 15 137 12 [1,6,0,0,8,0,4,0,9,10,11,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873125cb41cb9462913c618830c2),(218,p 0xe9cc58e62873125ca41c990628f34518828c2),(217,p 0xe9cc58e62873125ca41c990628f2c518828c2),(218,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16186 : Forces 15 137 12 [1,6,0,0,8,0,4,0,9,10,0,11,3,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7223 : Forces 15 137 11 [1,6,0,0,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16181⟩, step16182⟩, True.intro⟩, step16183⟩, True.intro⟩, step16184⟩, True.intro⟩, True.intro⟩, step16185⟩, step16186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16187 : Forces 15 137 12 [1,6,0,0,8,0,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28004 : Forces 15 137 13 [1,6,11,0,8,0,4,0,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28005 : Forces 15 137 13 [1,6,11,12,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28006 : Forces 15 137 13 [1,6,11,0,8,12,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x74e62ce9ca4972d0714830941488e41872083902),(167,p 0x74e62ce9ca4972d0712830941478e41862083102),(667,p 0xe9cc5972949264a0e2106162106)] ?_
  decide +kernel

theorem step28007 : Forces 15 137 13 [1,6,11,0,8,0,4,12,9,0,10,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x74e62ce96a48b5205a8e4c931478c41852082902),(290,p 0x74e62ce96a48b520528e4c831468a41852082902),(289,p 0x3a73165cb524529044731458a41842082102),(290,p 0x74e62cb94a4911cc5162106)] ?_
  decide +kernel

theorem step28008 : Forces 15 137 13 [1,6,11,0,8,0,4,0,9,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28009 : Forces 15 137 13 [1,6,11,0,8,0,4,0,9,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step16188 : Forces 15 137 12 [1,6,11,0,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step28004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28005⟩, True.intro⟩, step28006⟩, True.intro⟩, step28007⟩, True.intro⟩, step28008⟩, True.intro⟩, step28009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16189 : Forces 15 137 12 [1,6,0,11,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 68 [(1,p 0xe9cc59d31492e520e4c9314418834518828c2),(4,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc59d2d492a520e4c831439882c518828c2),(1,p 0xe9cc5972d49264a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step16190 : Forces 15 137 12 [1,6,0,0,8,11,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10000 [(390,p 0xe9cc59d39492e5a0e29061282913c718838c2),(129,p 0xe9cc59d35492a520e250612828f34518828c2),(650,p 0x74e62cb94a493250710830b24318818c2)] ?_
  decide +kernel

theorem step16191 : Forces 15 137 12 [1,6,0,0,8,0,4,11,9,0,10,0,3,2] [] Required := by
  refine priced 100 [(5,p 0xe9cc59d314916a40b51c992628f2c518828c2),(2,p 0xe9cc5992d4916a40a51c990628f2c518828c2),(6,p 0x3a73165cb52488e628b24418820c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step16192 : Forces 15 137 12 [1,6,0,0,8,0,4,0,9,11,10,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873125cb41cb9462913c618830c2),(218,p 0xe9cc58e62873125ca41c990628f34518828c2),(217,p 0xe9cc58e62873125ca41c990628f2c518828c2),(218,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16193 : Forces 15 137 12 [1,6,0,0,8,0,4,0,9,0,10,11,3,2] [] Required := by
  refine priced 10000 [(278,p 0x3a72925cb41c992628f2c518828c2),(555,p 0x3a5a9254941c990628f2c518828c2),(556,p 0x2e52924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step7224 : Forces 15 137 11 [1,6,0,0,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16188⟩, step16189⟩, True.intro⟩, step16190⟩, True.intro⟩, step16191⟩, True.intro⟩, step16192⟩, True.intro⟩, step16193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7225 : Forces 15 137 11 [1,6,0,0,8,0,4,0,9,0,0,10,3,2] [] Required := by
  refine priced 10001 [(909,p 0xeba629254a41c990628f2c518828c2),(455,p 0xcaa52924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2966 : Forces 15 137 10 [1,6,0,0,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7219⟩, step7220⟩, True.intro⟩, step7221⟩, True.intro⟩, step7222⟩, True.intro⟩, step7223⟩, step7224⟩, step7225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7226 : Forces 15 137 11 [1,6,0,0,8,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16194 : Forces 15 137 12 [1,6,10,0,8,0,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16195 : Forces 15 137 12 [1,6,10,11,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16196 : Forces 15 137 12 [1,6,10,0,8,11,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step16197 : Forces 15 137 12 [1,6,10,0,8,0,4,11,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(164,p 0xeba72d464b4a05a4e54931478a41852082902),(820,p 0xeba72d45ca4a0524e4c831468a41852082902),(327,p 0x3ab96b51525281293911cc5162106)] ?_
  decide +kernel

theorem step28010 : Forces 15 137 13 [1,6,10,0,8,0,4,0,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28011 : Forces 15 137 13 [1,6,10,12,8,0,4,0,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step28012 : Forces 15 137 13 [1,6,10,0,8,12,4,0,11,9,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step28013 : Forces 15 137 13 [1,6,10,0,8,0,4,12,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step28014 : Forces 15 137 13 [1,6,10,0,8,0,4,0,11,9,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28015 : Forces 15 137 13 [1,6,10,0,8,0,4,0,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16198 : Forces 15 137 12 [1,6,10,0,8,0,4,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step28010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28011⟩, True.intro⟩, step28012⟩, True.intro⟩, step28013⟩, True.intro⟩, True.intro⟩, step28014⟩, step28015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16199 : Forces 15 137 12 [1,6,10,0,8,0,4,0,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16200 : Forces 15 137 12 [1,6,10,0,8,0,4,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7227 : Forces 15 137 11 [1,6,10,0,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16195⟩, True.intro⟩, step16196⟩, True.intro⟩, step16197⟩, step16198⟩, True.intro⟩, step16199⟩, step16200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7228 : Forces 15 137 11 [1,6,0,10,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step7229 : Forces 15 137 11 [1,6,0,0,8,10,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 9998 [(165,p 0x1d74e5a8eae5a0e290614828f3c718838c2),(83,p 0x1d74e5a8eae5a0e290612828f3c618830c2),(578,p 0x1d74e5a8caa520e250610828f2c518828c2),(83,p 0x7572d6a2a99083891c318818c2),(248,p 0x7572d6a2a89083891c318818c2),(83,p 0x1d2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step7230 : Forces 15 137 11 [1,6,0,0,8,0,4,10,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1d74e5a8c96940a49c992628f34518828c2),(164,p 0x1d74e5a8b96940a49c992628f2c518828c2),(328,p 0x1d74e5a8b96940a49c990628f2c518828c2),(328,p 0x1d74e5a8b94940a49c990628d2c518828c2),(327,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step7231 : Forces 15 137 11 [1,6,0,0,8,0,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x1d74e5a872d25cb41ca92628f34518828c2),(3,p 0x1d74e5a85ad254a41c990628f2c518828c2),(1,p 0x3a5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7232 : Forces 15 137 11 [1,6,0,0,8,0,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 10001 [(90,p 0x1d398b1cc51d5cb41ca92628f34518828c2),(770,p 0x1d398b1cc5195ca41c990628f34518828c2),(135,p 0xe9cc5974c941c88e628b24318818c2),(136,p 0x1cc61544841c78e62891c318818c2)] ?_
  decide +kernel

theorem step7233 : Forces 15 137 11 [1,6,0,0,8,0,4,0,0,9,0,10,3,2] [] Required := by
  refine priced 9999 [(317,p 0xe9cb51d54a41c990628f2c518828c2),(635,p 0xe9cb51754a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2967 : Forces 15 137 10 [1,6,0,0,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7227⟩, step7228⟩, True.intro⟩, step7229⟩, True.intro⟩, step7230⟩, step7231⟩, True.intro⟩, step7232⟩, step7233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2968 : Forces 15 137 10 [1,6,0,0,8,0,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 500 [(2,p 0x3a731675d5cb41ca9262913c718838c2),(1,p 0x3a731675d5cb41c992628f3c618830c2),(10,p 0x3a731675b5cb41c992628f34518828c2),(30,p 0x3a731675754a41c990628f2c518828c2),(14,p 0x3a73165d74c941c88e628b24318818c2),(16,p 0x94a418c6)] ?_
  decide +kernel

theorem step2969 : Forces 15 137 10 [1,6,0,0,8,0,4,0,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(909,p 0x1d75954a41c990628f2c518828c2),(182,p 0x1b5554c941c88e628b24318818c2),(182,p 0x175554c841c78c62891c318818c2),(182,p 0x5d54d121070e63091c318818c2)] ?_
  decide +kernel

theorem step1648 : Forces 15 137 9 [1,6,0,0,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2962⟩, step2963⟩, True.intro⟩, step2964⟩, True.intro⟩, step2965⟩, step2966⟩, step2967⟩, step2968⟩, step2969⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
