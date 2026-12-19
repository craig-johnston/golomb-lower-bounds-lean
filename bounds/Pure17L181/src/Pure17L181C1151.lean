import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91250 : Forces 17 181 15 [1,6,4,0,0,8,12,0,0,9,0,0,13,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step91251 : Forces 17 181 15 [1,6,4,14,0,8,12,0,0,9,0,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x8507350c272d46d92d0714831320a41051872883942),(114,p 0x8507350c26ad46d92d071483131ca40e51872883942),(18,p 0x8507350c26ad46592d071483131ca40e51872883942),(246,p 0x8507350ba6ad4657290714831118a40c51862883142),(13,p 0x8507350ba6ad4657290712831118a40c51852882942),(42,p 0x850734eb662d45d7250710830f18a40a51852882942),(464,p 0x2141cd3ad98b51754941c420c3c52902946),(41,p 0x2141cd36d98b51754941c420c3c52902946),(5,p 0x109ce69b64c5a8aa6420e3452902946),(36,p 0x20e71b64c5a8aa6420e3452902946),(5,p 0x20e71b64b5a8aa6420e3452902946),(39,p 0x20e71964b5a8aa6420e3452902946),(4,p 0x41ce32c96b5154c841c314a),(41,p 0x41ce32c96b5154c841c294a),(91,p 0x41ce32c96b51344841c294a),(5,p 0x10738c98b59344841c294a),(986,p 0x39ce325ad64c8420294a),(135,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step91252 : Forces 17 181 15 [1,6,4,0,14,8,12,0,0,9,0,0,13,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x8507350b66ad4657290714830841478e41862083102),(666,p 0x41ce325ad64c84202108),(2000,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step115282 : Forces 17 181 16 [1,6,4,0,0,8,12,14,0,9,0,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step115283 : Forces 17 181 16 [1,6,4,15,0,8,12,14,0,9,0,0,13,0,3,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step115284 : Forces 17 181 16 [1,6,4,0,15,8,12,14,0,9,0,0,13,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x2141cd42d9ab5192d2814938a49878c41862083102),(715,p 0x10738c96b5894a42108),(1428,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step115285 : Forces 17 181 16 [1,6,4,0,0,8,12,14,15,9,0,0,13,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e6a16cd5a862d22d682278c41862083102),(4,p 0x850734db262d42d691e58841842082102),(4,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step146249 : Forces 17 181 17 [1,6,4,0,0,8,12,14,0,9,15,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146250 : Forces 17 181 17 [1,6,4,16,0,8,12,14,0,9,15,0,13,0,3,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step146251 : Forces 17 181 17 [1,6,4,0,16,8,12,14,0,9,15,0,13,0,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step146252 : Forces 17 181 17 [1,6,4,0,0,8,12,14,16,9,15,0,13,0,3,2] [] Required := by
  refine priced 9996 [(256,p 0x42839a84d62c6b1431892278e41862083102),(1282,p 0x2141cd366316318a1e58841842082102),(1283,p 0xc630294a)] ?_
  decide +kernel

theorem step168370 : Forces 17 181 18 [1,6,4,0,0,8,12,14,0,9,15,16,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168371 : Forces 17 181 18 [1,6,4,17,0,8,12,14,0,9,15,16,13,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x42839a41cc325a5029271493111ca40e51862883142),(1250,p 0x839c5494a0314a),(833,p 0x20e70a4a4314a)] ?_
  decide +kernel

theorem step168372 : Forces 17 181 18 [1,6,4,0,17,8,12,14,0,9,15,16,13,0,3,2] [] Required := by
  refine priced 5001 [(349,p 0x42839a41cc1ce5992d2814938a49878c41862083102),(116,p 0x42839a5494a048841842082102),(814,p 0xe7384a52)] ?_
  decide +kernel

theorem step168373 : Forces 17 181 18 [1,6,4,0,0,8,12,14,17,9,15,16,13,0,3,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step168374 : Forces 17 181 18 [1,6,4,0,0,8,12,14,0,9,15,16,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146253 : Forces 17 181 17 [1,6,4,0,0,8,12,14,0,9,15,16,13,0,3,2] [] Required := by
  refine splitGap ?_ step168370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168371⟩, step168372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146254 : Forces 17 181 17 [1,6,4,0,0,8,12,14,0,9,15,0,13,16,3,2] [] Required := by
  refine collision 5 8 12 16 34 ?_
  decide +kernel

theorem step115286 : Forces 17 181 16 [1,6,4,0,0,8,12,14,0,9,15,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146250⟩, step146251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146252⟩, True.intro⟩, True.intro⟩, step146253⟩, True.intro⟩, step146254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115287 : Forces 17 181 16 [1,6,4,0,0,8,12,14,0,9,0,15,13,0,3,2] [] Required := by
  refine priced 10001 [(625,p 0x42839a41cc3a6ad464b4a0524e29262278c41862083102),(469,p 0x850734c96b51525281a48841842082102),(937,p 0x39ce16b5894a4294a),(782,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step115288 : Forces 17 181 16 [1,6,4,0,0,8,12,14,0,9,0,0,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91253 : Forces 17 181 15 [1,6,4,0,0,8,12,14,0,9,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115283⟩, step115284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115285⟩, True.intro⟩, step115286⟩, step115287⟩, True.intro⟩, step115288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115289 : Forces 17 181 16 [1,6,4,0,0,8,12,0,14,9,0,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step115290 : Forces 17 181 16 [1,6,4,15,0,8,12,0,14,9,0,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x42839a861396a1ab4992d0714831320a41051872883942),(114,p 0x42839a861356a1ab4992d071483131ca40e51872883942),(18,p 0x42839a861356a18b4992d071483131ca40e51872883942),(246,p 0x42839a85d356a18b497290714831118a40c51862883142),(13,p 0x42839a85d356a18b497290712831118a40c51852882942),(42,p 0x42839a75b316a16b497250710830f18a40a51852882942),(464,p 0x10a0e69d6cc5a85ad254941c420c3c52902946),(41,p 0x10a0e69b6cc5a85ad254941c420c3c52902946),(5,p 0x42739a6d9316a26420e3452902946),(36,p 0x839c6d9316a26420e3452902946),(5,p 0x839c6d92d6a26420e3452902946),(39,p 0x839c6592d6a26420e3452902946),(4,p 0x10738cb25ad44c841c314a),(41,p 0x10738cb25ad44c841c294a),(91,p 0x10738cb25ad444841c294a),(5,p 0x41ce3262d644841c294a),(986,p 0xe738c96b588420294a),(135,p 0x739c64b5ac4210)] ?_
  decide +kernel

theorem step115291 : Forces 17 181 16 [1,6,4,0,15,8,12,0,14,9,0,0,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step115292 : Forces 17 181 16 [1,6,4,0,0,8,12,15,14,9,0,0,13,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e6a16cd5a862d22d682278c41862083102),(4,p 0x850734db262d42d691e58841842082102),(4,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step146255 : Forces 17 181 17 [1,6,4,0,0,8,12,0,14,9,15,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e29062678c41862083102),(4,p 0x42839a85062c6b1431892e5a0e29062278c41862083102),(12,p 0x42839a84e62c6b1431892e520e25062278c41852082902),(8,p 0x2141cd366316318a2a4a0e21061e58841842082102),(4,p 0x10738c98c59121071a2108),(2,p 0x1073863182108162108)] ?_
  decide +kernel

theorem step146256 : Forces 17 181 17 [1,6,4,16,0,8,12,0,14,9,15,0,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146257 : Forces 17 181 17 [1,6,4,0,16,8,12,0,14,9,15,0,13,0,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step146258 : Forces 17 181 17 [1,6,4,0,0,8,12,16,14,9,15,0,13,0,3,2] [] Required := by
  refine priced 9996 [(256,p 0x42839a84d62c6b1431892278e41862083102),(1282,p 0x2141cd366316318a1e58841842082102),(1283,p 0xc630294a)] ?_
  decide +kernel

theorem step168375 : Forces 17 181 18 [1,6,4,0,0,8,12,0,14,9,15,16,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168376 : Forces 17 181 18 [1,6,4,17,0,8,12,0,14,9,15,16,13,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x2141cd20e61729071483111ca40e51862883142),(1250,p 0x839c4c841c314a),(833,p 0x839c44841c314a)] ?_
  decide +kernel

theorem step168377 : Forces 17 181 18 [1,6,4,0,17,8,12,0,14,9,15,16,13,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x2141cd20e617290714830841478c41862083102),(1333,p 0x20e7084202108)] ?_
  decide +kernel

theorem step168378 : Forces 17 181 18 [1,6,4,0,0,8,12,17,14,9,15,16,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 29 ?_
  decide +kernel

theorem step168379 : Forces 17 181 18 [1,6,4,0,0,8,12,0,14,9,15,16,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146259 : Forces 17 181 17 [1,6,4,0,0,8,12,0,14,9,15,16,13,0,3,2] [] Required := by
  refine splitGap ?_ step168375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168376⟩, step168377⟩, True.intro⟩, True.intro⟩, step168378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146260 : Forces 17 181 17 [1,6,4,0,0,8,12,0,14,9,15,0,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x63182108162108)] ?_
  decide +kernel

theorem step115293 : Forces 17 181 16 [1,6,4,0,0,8,12,0,14,9,15,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146256⟩, step146257⟩, True.intro⟩, True.intro⟩, step146258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146259⟩, True.intro⟩, step146260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146261 : Forces 17 181 17 [1,6,4,0,0,8,12,0,14,9,0,15,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146262 : Forces 17 181 17 [1,6,4,16,0,8,12,0,14,9,0,15,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146263 : Forces 17 181 17 [1,6,4,0,16,8,12,0,14,9,0,15,13,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x2141cd20e61d356a18b497290714830941478e41862083102),(666,p 0x41ce16b5884202108),(1334,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step146264 : Forces 17 181 17 [1,6,4,0,0,8,12,16,14,9,0,15,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step168380 : Forces 17 181 18 [1,6,4,0,0,8,12,0,14,9,16,15,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168381 : Forces 17 181 18 [1,6,4,17,0,8,12,0,14,9,16,15,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step168382 : Forces 17 181 18 [1,6,4,0,17,8,12,0,14,9,16,15,13,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168383 : Forces 17 181 18 [1,6,4,0,0,8,12,17,14,9,16,15,13,0,3,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step168384 : Forces 17 181 18 [1,6,4,0,0,8,12,0,14,9,16,15,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146265 : Forces 17 181 17 [1,6,4,0,0,8,12,0,14,9,16,15,13,0,3,2] [] Required := by
  refine splitGap ?_ step168380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168381⟩, step168382⟩, True.intro⟩, True.intro⟩, step168383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146266 : Forces 17 181 17 [1,6,4,0,0,8,12,0,14,9,0,15,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step115294 : Forces 17 181 16 [1,6,4,0,0,8,12,0,14,9,0,15,13,0,3,2] [] Required := by
  refine splitGap ?_ step146261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146262⟩, step146263⟩, True.intro⟩, True.intro⟩, step146264⟩, True.intro⟩, True.intro⟩, step146265⟩, True.intro⟩, True.intro⟩, step146266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115295 : Forces 17 181 16 [1,6,4,0,0,8,12,0,14,9,0,0,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91254 : Forces 17 181 15 [1,6,4,0,0,8,12,0,14,9,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115290⟩, step115291⟩, True.intro⟩, True.intro⟩, step115292⟩, True.intro⟩, True.intro⟩, step115293⟩, step115294⟩, True.intro⟩, step115295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115296 : Forces 17 181 16 [1,6,4,0,0,8,12,0,0,9,14,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step115297 : Forces 17 181 16 [1,6,4,15,0,8,12,0,0,9,14,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x42839a85062c73146d92d0714831320a41051872883942),(114,p 0x42839a85062c6b146d92d071483131ca40e51872883942),(18,p 0x42839a85062c6b146592d071483131ca40e51872883942),(246,p 0x42839a84e62c6b14657290714831118a40c51862883142),(13,p 0x42839a84e62c6b14657290712831118a40c51852882942),(42,p 0x42839a74d62c63145d7250710830f18a40a51852882942),(464,p 0x10a0e69d358b18c51754941c420c3c52902946),(41,p 0x10a0e69b358b18c51754941c420c3c52902946),(5,p 0x84e734d98c58c628aa6420e3452902946),(36,p 0x10738d98c58c628aa6420e3452902946),(5,p 0x839c6cc62caa6420e3452902946),(39,p 0x839c64c62caa6420e3452902946),(4,p 0x10738c98c5954c841c314a),(41,p 0x10738c98c5954c841c294a),(96,p 0x10738c98c59344841c294a),(986,p 0xe73863184c8420294a),(135,p 0x739c318c264210)] ?_
  decide +kernel

theorem step115298 : Forces 17 181 16 [1,6,4,0,15,8,12,0,0,9,14,0,13,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step146267 : Forces 17 181 17 [1,6,4,0,0,8,12,15,0,9,14,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146268 : Forces 17 181 17 [1,6,4,16,0,8,12,15,0,9,14,0,13,0,3,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step146269 : Forces 17 181 17 [1,6,4,0,16,8,12,15,0,9,14,0,13,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x10a0e6a1398b1ac5192d2814938a49878e41862083102),(344,p 0x41ce18c6094a42108),(2069,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step168385 : Forces 17 181 18 [1,6,4,0,0,8,12,15,16,9,14,0,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step168386 : Forces 17 181 18 [1,6,4,17,0,8,12,15,16,9,14,0,13,0,3,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step168387 : Forces 17 181 18 [1,6,4,0,17,8,12,15,16,9,14,0,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step168388 : Forces 17 181 18 [1,6,4,0,0,8,12,15,16,9,14,17,13,0,3,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step168389 : Forces 17 181 18 [1,6,4,0,0,8,12,15,16,9,14,0,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146270 : Forces 17 181 17 [1,6,4,0,0,8,12,15,16,9,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step168385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168386⟩, step168387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168388⟩, True.intro⟩, step168389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168390 : Forces 17 181 18 [1,6,4,0,0,8,12,15,0,9,14,16,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168391 : Forces 17 181 18 [1,6,4,17,0,8,12,15,0,9,14,16,13,0,3,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step168392 : Forces 17 181 18 [1,6,4,0,17,8,12,15,0,9,14,16,13,0,3,2] [] Required := by
  refine collision 4 8 9 13 52 ?_
  decide +kernel

theorem step168393 : Forces 17 181 18 [1,6,4,0,0,8,12,15,17,9,14,16,13,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168394 : Forces 17 181 18 [1,6,4,0,0,8,12,15,0,9,14,16,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146271 : Forces 17 181 17 [1,6,4,0,0,8,12,15,0,9,14,16,13,0,3,2] [] Required := by
  refine splitGap ?_ step168390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168391⟩, step168392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146272 : Forces 17 181 17 [1,6,4,0,0,8,12,15,0,9,14,0,13,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59525281a48841842082102),(1,p 0x18c6094a4294a)] ?_
  decide +kernel

theorem step115299 : Forces 17 181 16 [1,6,4,0,0,8,12,15,0,9,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146268⟩, step146269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146270⟩, True.intro⟩, True.intro⟩, step146271⟩, True.intro⟩, step146272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146273 : Forces 17 181 17 [1,6,4,0,0,8,12,0,15,9,14,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e29062678c41862083102),(4,p 0x42839a85062c6b1431892e5a0e29062278c41862083102),(12,p 0x42839a84e62c6b1431892e520e25062278c41852082902),(8,p 0x2141cd366316318a2a4a0e21061e58841842082102),(4,p 0x10738c98c59121071a2108),(2,p 0x1073863182108162108)] ?_
  decide +kernel

theorem step146274 : Forces 17 181 17 [1,6,4,16,0,8,12,0,15,9,14,0,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146275 : Forces 17 181 17 [1,6,4,0,16,8,12,0,15,9,14,0,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step168395 : Forces 17 181 18 [1,6,4,0,0,8,12,16,15,9,14,0,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step168396 : Forces 17 181 18 [1,6,4,17,0,8,12,16,15,9,14,0,13,0,3,2] [] Required := by
  refine collision 0 4 6 8 28 ?_
  decide +kernel

theorem step168397 : Forces 17 181 18 [1,6,4,0,17,8,12,16,15,9,14,0,13,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x10a0e6a1358b1ac50c62478e41862083102),(5,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step168398 : Forces 17 181 18 [1,6,4,0,0,8,12,16,15,9,14,17,13,0,3,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step168399 : Forces 17 181 18 [1,6,4,0,0,8,12,16,15,9,14,0,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146276 : Forces 17 181 17 [1,6,4,0,0,8,12,16,15,9,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step168395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168396⟩, step168397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168398⟩, True.intro⟩, step168399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168400 : Forces 17 181 18 [1,6,4,0,0,8,12,0,15,9,14,16,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168401 : Forces 17 181 18 [1,6,4,17,0,8,12,0,15,9,14,16,13,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x2141cd20e61729071483111ca40e51862883142),(1250,p 0x839c4c841c314a),(833,p 0x839c44841c314a)] ?_
  decide +kernel

theorem step168402 : Forces 17 181 18 [1,6,4,0,17,8,12,0,15,9,14,16,13,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc1ce597290714830841478e41862083102),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step168403 : Forces 17 181 18 [1,6,4,0,0,8,12,17,15,9,14,16,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 29 ?_
  decide +kernel

theorem step168404 : Forces 17 181 18 [1,6,4,0,0,8,12,0,15,9,14,16,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146277 : Forces 17 181 17 [1,6,4,0,0,8,12,0,15,9,14,16,13,0,3,2] [] Required := by
  refine splitGap ?_ step168400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168401⟩, step168402⟩, True.intro⟩, True.intro⟩, step168403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146278 : Forces 17 181 17 [1,6,4,0,0,8,12,0,15,9,14,0,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x63182108162108)] ?_
  decide +kernel

theorem step115300 : Forces 17 181 16 [1,6,4,0,0,8,12,0,15,9,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146274⟩, step146275⟩, True.intro⟩, True.intro⟩, step146276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146277⟩, True.intro⟩, step146278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146279 : Forces 17 181 17 [1,6,4,0,0,8,12,0,0,9,14,15,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step146280 : Forces 17 181 17 [1,6,4,16,0,8,12,0,0,9,14,15,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146281 : Forces 17 181 17 [1,6,4,0,16,8,12,0,0,9,14,15,13,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x2141cd20e61072c7b946d92d0714830941478e41872083902),(588,p 0x839c4c84202108),(589,p 0x264210)] ?_
  decide +kernel

theorem step146282 : Forces 17 181 17 [1,6,4,0,0,8,12,16,0,9,14,15,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step168405 : Forces 17 181 18 [1,6,4,0,0,8,12,0,16,9,14,15,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168406 : Forces 17 181 18 [1,6,4,17,0,8,12,0,16,9,14,15,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step168407 : Forces 17 181 18 [1,6,4,0,17,8,12,0,16,9,14,15,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step168408 : Forces 17 181 18 [1,6,4,0,0,8,12,17,16,9,14,15,13,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step168409 : Forces 17 181 18 [1,6,4,0,0,8,12,0,16,9,14,15,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146283 : Forces 17 181 17 [1,6,4,0,0,8,12,0,16,9,14,15,13,0,3,2] [] Required := by
  refine splitGap ?_ step168405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168406⟩, step168407⟩, True.intro⟩, True.intro⟩, step168408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146284 : Forces 17 181 17 [1,6,4,0,0,8,12,0,0,9,14,15,13,16,3,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step115301 : Forces 17 181 16 [1,6,4,0,0,8,12,0,0,9,14,15,13,0,3,2] [] Required := by
  refine splitGap ?_ step146279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146280⟩, step146281⟩, True.intro⟩, True.intro⟩, step146282⟩, step146283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115302 : Forces 17 181 16 [1,6,4,0,0,8,12,0,0,9,14,0,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91255 : Forces 17 181 15 [1,6,4,0,0,8,12,0,0,9,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115297⟩, step115298⟩, True.intro⟩, True.intro⟩, step115299⟩, step115300⟩, True.intro⟩, True.intro⟩, step115301⟩, True.intro⟩, step115302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115303 : Forces 17 181 16 [1,6,4,0,0,8,12,0,0,9,0,14,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step115304 : Forces 17 181 16 [1,6,4,15,0,8,12,0,0,9,0,14,13,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x42839a41cc3a6ad465729071283111ca40c51852882942),(769,p 0x10738c96b5154c841c314a)] ?_
  decide +kernel

theorem step115305 : Forces 17 181 16 [1,6,4,0,15,8,12,0,0,9,0,14,13,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x42839a41cc3e6ad4657290714830841478e41862083102),(2143,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step115306 : Forces 17 181 16 [1,6,4,0,0,8,12,15,0,9,0,14,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step146285 : Forces 17 181 17 [1,6,4,0,0,8,12,0,15,9,0,14,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146286 : Forces 17 181 17 [1,6,4,16,0,8,12,0,15,9,0,14,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146287 : Forces 17 181 17 [1,6,4,0,16,8,12,0,15,9,0,14,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step168410 : Forces 17 181 18 [1,6,4,0,0,8,12,16,15,9,0,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step168411 : Forces 17 181 18 [1,6,4,17,0,8,12,16,15,9,0,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168412 : Forces 17 181 18 [1,6,4,0,17,8,12,16,15,9,0,14,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd20e61b356a18b48b5a078c41862083102),(3077,p 0xe7385ad6)] ?_
  decide +kernel

theorem step168413 : Forces 17 181 18 [1,6,4,0,0,8,12,16,15,9,17,14,13,0,3,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step168414 : Forces 17 181 18 [1,6,4,0,0,8,12,16,15,9,0,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146288 : Forces 17 181 17 [1,6,4,0,0,8,12,16,15,9,0,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168411⟩, step168412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168413⟩, True.intro⟩, True.intro⟩, step168414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168415 : Forces 17 181 18 [1,6,4,0,0,8,12,0,15,9,16,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168416 : Forces 17 181 18 [1,6,4,17,0,8,12,0,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168417 : Forces 17 181 18 [1,6,4,0,17,8,12,0,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168418 : Forces 17 181 18 [1,6,4,0,0,8,12,17,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168419 : Forces 17 181 18 [1,6,4,0,0,8,12,0,15,9,16,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146289 : Forces 17 181 17 [1,6,4,0,0,8,12,0,15,9,16,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168416⟩, step168417⟩, True.intro⟩, True.intro⟩, step168418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146290 : Forces 17 181 17 [1,6,4,0,0,8,12,0,15,9,0,14,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step115307 : Forces 17 181 16 [1,6,4,0,0,8,12,0,15,9,0,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step146285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146286⟩, step146287⟩, True.intro⟩, True.intro⟩, step146288⟩, True.intro⟩, True.intro⟩, step146289⟩, True.intro⟩, True.intro⟩, step146290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146291 : Forces 17 181 17 [1,6,4,0,0,8,12,0,0,9,15,14,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step146292 : Forces 17 181 17 [1,6,4,16,0,8,12,0,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146293 : Forces 17 181 17 [1,6,4,0,16,8,12,0,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step168420 : Forces 17 181 18 [1,6,4,0,0,8,12,16,0,9,15,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168421 : Forces 17 181 18 [1,6,4,17,0,8,12,16,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168422 : Forces 17 181 18 [1,6,4,0,17,8,12,16,0,9,15,14,13,0,3,2] [] Required := by
  refine priced 5001 [(349,p 0x42839a41cc1ce5992d2814938a49878c41862083102),(116,p 0x42839a5494a048841842082102),(814,p 0xe7384a52)] ?_
  decide +kernel

theorem step168423 : Forces 17 181 18 [1,6,4,0,0,8,12,16,17,9,15,14,13,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step168424 : Forces 17 181 18 [1,6,4,0,0,8,12,16,0,9,15,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146294 : Forces 17 181 17 [1,6,4,0,0,8,12,16,0,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168421⟩, step168422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168425 : Forces 17 181 18 [1,6,4,0,0,8,12,0,16,9,15,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168426 : Forces 17 181 18 [1,6,4,17,0,8,12,0,16,9,15,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168427 : Forces 17 181 18 [1,6,4,0,17,8,12,0,16,9,15,14,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step168428 : Forces 17 181 18 [1,6,4,0,0,8,12,17,16,9,15,14,13,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step168429 : Forces 17 181 18 [1,6,4,0,0,8,12,0,16,9,15,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146295 : Forces 17 181 17 [1,6,4,0,0,8,12,0,16,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168426⟩, step168427⟩, True.intro⟩, True.intro⟩, step168428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146296 : Forces 17 181 17 [1,6,4,0,0,8,12,0,0,9,15,14,13,16,3,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step115308 : Forces 17 181 16 [1,6,4,0,0,8,12,0,0,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step146291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146292⟩, step146293⟩, True.intro⟩, True.intro⟩, step146294⟩, step146295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115309 : Forces 17 181 16 [1,6,4,0,0,8,12,0,0,9,0,14,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91256 : Forces 17 181 15 [1,6,4,0,0,8,12,0,0,9,0,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step115303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115304⟩, step115305⟩, True.intro⟩, True.intro⟩, step115306⟩, step115307⟩, True.intro⟩, step115308⟩, True.intro⟩, True.intro⟩, step115309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91257 : Forces 17 181 15 [1,6,4,0,0,8,12,0,0,9,0,0,13,14,3,2] [] Required := by
  refine priced 10000 [(18,p 0x2184e5a8db25a0e29062689041872083902),(114,p 0x2184d5a8db25a0e29062678e41872083902),(18,p 0x2184d5a8cb25a0e29062678e41872083902),(246,p 0x2174d5a8cae520e29062268c41862083102),(13,p 0x2174d5a8cae520e25062268c41852082902),(42,p 0x1d6cc5a8bae4a0e21061e68a41852082902),(464,p 0x1d6cc5a8baa4a0e21061e58a41842082102),(41,p 0x1b6cc5a8baa4a0e21061e58a41842082102),(41,p 0xdb262d455321071a58a41842082102),(5,p 0xdb25ad455321071a58a41842082102),(39,p 0xcb25ad455321071a58a41842082102),(4,p 0xcb25ad455321071a48841842082102),(41,p 0xcb25ad455321071648841842082102),(91,p 0xcb25ad44d121071648841842082102),(5,p 0x3262d64d121071648841842082102),(986,p 0x325ad64c8420294a),(135,p 0x192d6b264210)] ?_
  decide +kernel

theorem step71898 : Forces 17 181 14 [1,6,4,0,0,8,12,0,0,9,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step91250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91251⟩, step91252⟩, True.intro⟩, True.intro⟩, step91253⟩, step91254⟩, True.intro⟩, step91255⟩, step91256⟩, True.intro⟩, step91257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71899 : Forces 17 181 14 [1,6,4,0,0,8,12,0,0,9,0,0,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5932108162108)] ?_
  decide +kernel

theorem step71900 : Forces 17 181 14 [1,6,4,0,0,8,0,12,0,9,0,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e62678c41862083102),(4,p 0x2186184d5a8c96941728e62278c41862083102),(12,p 0x2186174d5a8c96941524e62278c41852082902),(8,p 0x2185b64c5a8b94941320e61e58841842082102),(4,p 0x85b6592d6a1494911ce61a2108),(2,p 0x85b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step71901 : Forces 17 181 14 [1,6,4,13,0,8,0,12,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x10c30c282d46cc4a0b9673151ca40e51872883942),(129,p 0x10c30c272d46cc4a0b9473111ca40e51862883142),(42,p 0x10c30ba6ad464b4a0a9273111ca40c51862883142),(428,p 0x10c30b66ad464b4a0a92731118a40c51852882942),(256,p 0x430b6c98b51729282241cc3c52902946),(43,p 0x85d6d9316a2a5250448398314a),(299,p 0x216d95cb5a85252447398294a),(171,p 0x3ad98c60739c294a)] ?_
  decide +kernel

theorem step71902 : Forces 17 181 14 [1,6,4,0,13,8,0,12,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x10c30b66ad464b4a0a94730839478c41862083102),(715,p 0x216d92d6b12948739c2108),(1428,p 0xeb6c96b5894a439ce)] ?_
  decide +kernel

theorem step91258 : Forces 17 181 15 [1,6,4,0,0,8,13,12,0,9,0,0,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a05a4e29262678c41862083102),(4,p 0x10c30c26ad464b4a05a4e29262278c41862083102),(12,p 0x10c30ba6ad464b4a0524e25262278c41852082902),(8,p 0x8616d9316a2e525025271e58841842082102),(4,p 0x10b6cb25ad429291a2108),(2,p 0x42db25ad62529162108)] ?_
  decide +kernel

theorem step91259 : Forces 17 181 15 [1,6,4,14,0,8,13,12,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step91260 : Forces 17 181 15 [1,6,4,0,14,8,13,12,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(645,p 0x86185b356a325a50292714930949478e41862083102),(968,p 0x10b6c96b5894a42108),(1290,p 0x75b64b5ac4a52)] ?_
  decide +kernel

theorem step91261 : Forces 17 181 15 [1,6,4,0,0,8,13,12,14,9,0,0,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x218616cd5a862d22d682678c41862083102),(4,p 0x10c2db262d42d691e58841842082102),(3,p 0x1b64b5ac294a)] ?_
  decide +kernel

theorem step115310 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,14,0,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step115311 : Forces 17 181 16 [1,6,4,15,0,8,13,12,0,9,14,0,0,0,3,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step115312 : Forces 17 181 16 [1,6,4,0,15,8,13,12,0,9,14,0,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step115313 : Forces 17 181 16 [1,6,4,0,0,8,13,12,15,9,14,0,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x86184d62c6b1431892278e41862083102),(2083,p 0x85b64c62c6922106)] ?_
  decide +kernel

theorem step146297 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,14,15,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step146298 : Forces 17 181 17 [1,6,4,16,0,8,13,12,0,9,14,15,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0735635aa325a5029271293111ca40c51852882942),(769,p 0x10b66b585494a0314a)] ?_
  decide +kernel

theorem step146299 : Forces 17 181 17 [1,6,4,0,16,8,13,12,0,9,14,15,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x10c2835835ab1ad5192d2814938a49878e41862083102),(2083,p 0x426b5a2929122106)] ?_
  decide +kernel

theorem step146300 : Forces 17 181 17 [1,6,4,0,0,8,13,12,16,9,14,15,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step168430 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,14,15,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168431 : Forces 17 181 18 [1,6,4,17,0,8,13,12,0,9,14,15,16,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step168432 : Forces 17 181 18 [1,6,4,0,17,8,13,12,0,9,14,15,16,0,3,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step168433 : Forces 17 181 18 [1,6,4,0,0,8,13,12,17,9,14,15,16,0,3,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step168434 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,14,15,16,17,3,2] [] Required := by
  refine collision 9 12 12 16 38 ?_
  decide +kernel

theorem step146301 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,14,15,16,0,3,2] [] Required := by
  refine splitGap ?_ step168430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168431⟩, step168432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146302 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,14,15,0,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115314 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,14,15,0,0,3,2] [] Required := by
  refine splitGap ?_ step146297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146298⟩, step146299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146301⟩, step146302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146303 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,14,0,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146304 : Forces 17 181 17 [1,6,4,16,0,8,13,12,0,9,14,0,15,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x10738d98c59525281a2948)] ?_
  decide +kernel

theorem step146305 : Forces 17 181 17 [1,6,4,0,16,8,13,12,0,9,14,0,15,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x10a0e6a1398b1ac5192d2814938a49878e41862083102),(344,p 0x41ce18c6094a42108),(2069,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step146306 : Forces 17 181 17 [1,6,4,0,0,8,13,12,16,9,14,0,15,0,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step168435 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,14,16,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168436 : Forces 17 181 18 [1,6,4,17,0,8,13,12,0,9,14,16,15,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step168437 : Forces 17 181 18 [1,6,4,0,17,8,13,12,0,9,14,16,15,0,3,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step176211 : Forces 17 181 19 [1,6,4,0,0,8,13,12,17,9,14,16,15,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step176212 : Forces 17 181 19 [1,6,4,18,0,8,13,12,17,9,14,16,15,0,3,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step176213 : Forces 17 181 19 [1,6,4,0,18,8,13,12,17,9,14,16,15,0,3,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step176214 : Forces 17 181 19 [1,6,4,0,0,8,13,12,17,9,14,16,15,18,3,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step168438 : Forces 17 181 18 [1,6,4,0,0,8,13,12,17,9,14,16,15,0,3,2] [] Required := by
  refine splitGap ?_ step176211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176212⟩, step176213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168439 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,14,16,15,17,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a48841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step146307 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,14,16,15,0,3,2] [] Required := by
  refine splitGap ?_ step168435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168436⟩, step168437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146308 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,14,0,15,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115315 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,14,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step146303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146304⟩, step146305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146306⟩, True.intro⟩, True.intro⟩, step146307⟩, True.intro⟩, step146308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115316 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,14,0,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step91262 : Forces 17 181 15 [1,6,4,0,0,8,13,12,0,9,14,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step115310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115311⟩, step115312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115313⟩, True.intro⟩, True.intro⟩, step115314⟩, step115315⟩, step115316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115317 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,0,14,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step115318 : Forces 17 181 16 [1,6,4,15,0,8,13,12,0,9,0,14,0,0,3,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step115319 : Forces 17 181 16 [1,6,4,0,15,8,13,12,0,9,0,14,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x218506b0d9ab5192d2814938a49878e41862083102),(666,p 0x2135ad16b5894a42108),(2000,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step115320 : Forces 17 181 16 [1,6,4,0,0,8,13,12,15,9,0,14,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x10c283586cd5a862d22d682278c41862083102),(1905,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step146309 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,15,14,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step146310 : Forces 17 181 17 [1,6,4,16,0,8,13,12,0,9,15,14,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0735635aa325a5029271293111ca40c51852882942),(769,p 0x10b66b585494a0314a)] ?_
  decide +kernel

theorem step146311 : Forces 17 181 17 [1,6,4,0,16,8,13,12,0,9,15,14,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step146312 : Forces 17 181 17 [1,6,4,0,0,8,13,12,16,9,15,14,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step168440 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,15,14,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168441 : Forces 17 181 18 [1,6,4,17,0,8,13,12,0,9,15,14,16,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step168442 : Forces 17 181 18 [1,6,4,0,17,8,13,12,0,9,15,14,16,0,3,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step168443 : Forces 17 181 18 [1,6,4,0,0,8,13,12,17,9,15,14,16,0,3,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step168444 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,15,14,16,17,3,2] [] Required := by
  refine collision 9 12 12 16 38 ?_
  decide +kernel

theorem step146313 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,15,14,16,0,3,2] [] Required := by
  refine splitGap ?_ step168440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168441⟩, step168442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146314 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,15,14,0,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115321 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,15,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step146309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146310⟩, step146311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146313⟩, step146314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146315 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,0,14,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step146316 : Forces 17 181 17 [1,6,4,16,0,8,13,12,0,9,0,14,15,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x2141cd20e61d356a325a5029271293111ca40c51852882942),(769,p 0x41ce325ad45494a0314a)] ?_
  decide +kernel

theorem step146317 : Forces 17 181 17 [1,6,4,0,16,8,13,12,0,9,0,14,15,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(1539,p 0x1ee70b5ac4a52)] ?_
  decide +kernel

theorem step146318 : Forces 17 181 17 [1,6,4,0,0,8,13,12,16,9,0,14,15,0,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step146319 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,16,14,15,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step146320 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,0,14,15,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115322 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,0,14,15,0,3,2] [] Required := by
  refine splitGap ?_ step146315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146316⟩, step146317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146318⟩, True.intro⟩, step146319⟩, True.intro⟩, True.intro⟩, step146320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115323 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,0,14,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step91263 : Forces 17 181 15 [1,6,4,0,0,8,13,12,0,9,0,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step115317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115318⟩, step115319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115320⟩, True.intro⟩, step115321⟩, True.intro⟩, step115322⟩, step115323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115324 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,0,0,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step115325 : Forces 17 181 16 [1,6,4,15,0,8,13,12,0,9,0,0,14,0,3,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step115326 : Forces 17 181 16 [1,6,4,0,15,8,13,12,0,9,0,0,14,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x2141cd42d9ab5192d2814938a49878c41862083102),(715,p 0x10738c96b5894a42108),(1428,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step115327 : Forces 17 181 16 [1,6,4,0,0,8,13,12,15,9,0,0,14,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e6a16cd5a862d22d682278c41862083102),(4,p 0x850734db262d42d691e58841842082102),(4,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step146321 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,15,0,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146322 : Forces 17 181 17 [1,6,4,16,0,8,13,12,0,9,15,0,14,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x10738d98c59525281a2948)] ?_
  decide +kernel

theorem step146323 : Forces 17 181 17 [1,6,4,0,16,8,13,12,0,9,15,0,14,0,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step146324 : Forces 17 181 17 [1,6,4,0,0,8,13,12,16,9,15,0,14,0,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step168445 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,15,16,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168446 : Forces 17 181 18 [1,6,4,17,0,8,13,12,0,9,15,16,14,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step168447 : Forces 17 181 18 [1,6,4,0,17,8,13,12,0,9,15,16,14,0,3,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step168448 : Forces 17 181 18 [1,6,4,0,0,8,13,12,17,9,15,16,14,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x42839a41cc2278c41862083102),(4,p 0x2141cd1e58841842082102)] ?_
  decide +kernel

theorem step168449 : Forces 17 181 18 [1,6,4,0,0,8,13,12,0,9,15,16,14,17,3,2] [] Required := by
  refine collision 10 12 12 14 31 ?_
  decide +kernel

theorem step146325 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,15,16,14,0,3,2] [] Required := by
  refine splitGap ?_ step168445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168446⟩, step168447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146326 : Forces 17 181 17 [1,6,4,0,0,8,13,12,0,9,15,0,14,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115328 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,15,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step146321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146322⟩, step146323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146324⟩, True.intro⟩, True.intro⟩, step146325⟩, True.intro⟩, step146326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115329 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,0,15,14,0,3,2] [] Required := by
  refine priced 10001 [(513,p 0x42839a41cc366ad464b4a0524e29262278c41862083102),(256,p 0x10a0e699316a2e525025271e58841842082102),(513,p 0x84f734c96b51525281a48841842082102),(1282,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step115330 : Forces 17 181 16 [1,6,4,0,0,8,13,12,0,9,0,0,14,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step91264 : Forces 17 181 15 [1,6,4,0,0,8,13,12,0,9,0,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step115324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115325⟩, step115326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115327⟩, True.intro⟩, step115328⟩, step115329⟩, True.intro⟩, step115330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91265 : Forces 17 181 15 [1,6,4,0,0,8,13,12,0,9,0,0,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad62529162108)] ?_
  decide +kernel

theorem step71903 : Forces 17 181 14 [1,6,4,0,0,8,13,12,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step91258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91259⟩, step91260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91261⟩, True.intro⟩, step91262⟩, step91263⟩, step91264⟩, step91265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71904 : Forces 17 181 14 [1,6,4,0,0,8,0,12,13,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x10c30b66ad4316916b41524e62268c41852082902),(278,p 0x8616d9316a16b49320e61e58841842082102),(278,p 0x42db2c96b5111ce61a2108)] ?_
  decide +kernel

end Pure17L181
