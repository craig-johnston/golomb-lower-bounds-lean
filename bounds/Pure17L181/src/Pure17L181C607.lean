import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65578 : Forces 17 181 14 [1,3,8,0,0,9,0,0,0,6,0,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51965728e62678c41862083102),(4,p 0x2141cd4309ab5195d728e62278c41862083102),(12,p 0x2141cd42e9ab5195d524e62278c41852082902),(8,p 0x2141cd36c98b51755320e61e58841842082102),(4,p 0x41ce32c96b5154511ce61a2108),(2,p 0x41ce325ad64d11ce7162108)] ?_
  decide +kernel

theorem step65579 : Forces 17 181 14 [1,3,8,13,0,9,0,0,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0x10a0e6a16cd5a8caea94730f1ca40c51862883142),(416,p 0x10a0e69d6cd5a8baa990730f18a40a51852882942),(834,p 0x84e734db25ad4553447398314a),(416,p 0x64b5ac9a239ce),(417,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step65580 : Forces 17 181 14 [1,3,8,0,13,9,0,0,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x10a0e6a174d5a8caea94730839478c41862083102),(263,p 0x10a0e6a174d5a8caea92730839468c41862083102),(264,p 0x839c6572d6a2a89e39cc),(1052,p 0x739c64b5ac9a239ce),(263,p 0x739c2d6b2239ce)] ?_
  decide +kernel

theorem step81897 : Forces 17 181 15 [1,3,8,0,0,9,13,0,0,6,0,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step81898 : Forces 17 181 15 [1,3,8,14,0,9,13,0,0,6,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step81899 : Forces 17 181 15 [1,3,8,0,14,9,13,0,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x8507350ba6ad4657290714830841478c41862083102),(1,p 0x84e734cae5ad45484202108),(5,p 0x1ce7192d6b264210),(1,p 0x739c64b5ac4210)] ?_
  decide +kernel

theorem step102284 : Forces 17 181 16 [1,3,8,0,0,9,13,14,0,6,0,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102285 : Forces 17 181 16 [1,3,8,15,0,9,13,14,0,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step129213 : Forces 17 181 17 [1,3,8,0,15,9,13,14,0,6,0,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a3262502d2714930949478c41862083102),(4,p 0x2141cd4309ab5192d2816938a49878c41862083102),(12,p 0x2141cd42e9ab5192d2814938949878c41852082902),(8,p 0x10a0e69b64c5a8b94940949c58841842082102),(4,p 0x41ce32c96b50a4a42108),(2,p 0x10738c96b5894a42108)] ?_
  decide +kernel

theorem step129214 : Forces 17 181 17 [1,3,8,16,15,9,13,14,0,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step129215 : Forces 17 181 17 [1,3,8,0,15,9,13,14,16,6,0,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129216 : Forces 17 181 17 [1,3,8,0,15,9,13,14,0,6,16,0,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129217 : Forces 17 181 17 [1,3,8,0,15,9,13,14,0,6,0,16,10,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(1539,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step129218 : Forces 17 181 17 [1,3,8,0,15,9,13,14,0,6,0,0,10,16,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42e9ab5192d2814938a49878c41862083102),(1333,p 0x36b96b50a4a42108)] ?_
  decide +kernel

theorem step102286 : Forces 17 181 16 [1,3,8,0,15,9,13,14,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129215⟩, True.intro⟩, step129216⟩, step129217⟩, True.intro⟩, step129218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102287 : Forces 17 181 16 [1,3,8,0,0,9,13,14,15,6,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step129219 : Forces 17 181 17 [1,3,8,0,0,9,13,14,0,6,15,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129220 : Forces 17 181 17 [1,3,8,16,0,9,13,14,0,6,15,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step155990 : Forces 17 181 18 [1,3,8,0,16,9,13,14,0,6,15,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155991 : Forces 17 181 18 [1,3,8,17,16,9,13,14,0,6,15,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step155992 : Forces 17 181 18 [1,3,8,0,16,9,13,14,17,6,15,0,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step155993 : Forces 17 181 18 [1,3,8,0,16,9,13,14,0,6,15,17,10,0,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step155994 : Forces 17 181 18 [1,3,8,0,16,9,13,14,0,6,15,0,10,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step129221 : Forces 17 181 17 [1,3,8,0,16,9,13,14,0,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step155990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155992⟩, True.intro⟩, True.intro⟩, step155993⟩, True.intro⟩, step155994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129222 : Forces 17 181 17 [1,3,8,0,0,9,13,14,16,6,15,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step155995 : Forces 17 181 18 [1,3,8,0,0,9,13,14,0,6,15,16,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155996 : Forces 17 181 18 [1,3,8,17,0,9,13,14,0,6,15,16,10,0,5,2] [] Required := by
  refine priced 5000 [(263,p 0x850734839839cb325a5029271293111ca40c51862883142),(395,p 0x2141cd2e525025271e2948)] ?_
  decide +kernel

theorem step155997 : Forces 17 181 18 [1,3,8,0,17,9,13,14,0,6,15,16,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step155998 : Forces 17 181 18 [1,3,8,0,0,9,13,14,17,6,15,16,10,0,5,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step155999 : Forces 17 181 18 [1,3,8,0,0,9,13,14,0,6,15,16,10,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step129223 : Forces 17 181 17 [1,3,8,0,0,9,13,14,0,6,15,16,10,0,5,2] [] Required := by
  refine splitGap ?_ step155995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155996⟩, step155997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129224 : Forces 17 181 17 [1,3,8,0,0,9,13,14,0,6,15,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102288 : Forces 17 181 16 [1,3,8,0,0,9,13,14,0,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129220⟩, step129221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129222⟩, True.intro⟩, True.intro⟩, step129223⟩, True.intro⟩, step129224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129225 : Forces 17 181 17 [1,3,8,0,0,9,13,14,0,6,0,15,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129226 : Forces 17 181 17 [1,3,8,16,0,9,13,14,0,6,0,15,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step129227 : Forces 17 181 17 [1,3,8,0,16,9,13,14,0,6,0,15,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step129228 : Forces 17 181 17 [1,3,8,0,0,9,13,14,16,6,0,15,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129229 : Forces 17 181 17 [1,3,8,0,0,9,13,14,0,6,16,15,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129230 : Forces 17 181 17 [1,3,8,0,0,9,13,14,0,6,0,15,10,16,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(1666,p 0x2e5ad429291a2108)] ?_
  decide +kernel

theorem step102289 : Forces 17 181 16 [1,3,8,0,0,9,13,14,0,6,0,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step129225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129226⟩, step129227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129228⟩, True.intro⟩, step129229⟩, True.intro⟩, True.intro⟩, step129230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102290 : Forces 17 181 16 [1,3,8,0,0,9,13,14,0,6,0,0,10,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step81900 : Forces 17 181 15 [1,3,8,0,0,9,13,14,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102285⟩, step102286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102287⟩, True.intro⟩, step102288⟩, step102289⟩, True.intro⟩, step102290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102291 : Forces 17 181 16 [1,3,8,0,0,9,13,0,14,6,0,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step102292 : Forces 17 181 16 [1,3,8,15,0,9,13,0,14,6,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42839a85b356a18b497290712830f1ca40c51862883142),(666,p 0x850734db662d42d692a420e21061a2948)] ?_
  decide +kernel

theorem step102293 : Forces 17 181 16 [1,3,8,0,15,9,13,0,14,6,0,0,10,0,5,2] [] Required := by
  refine priced 10003 [(172,p 0x42839a861416a1ab4992d0716830a41478e41872083902),(518,p 0x42839a85b356a18b497290714830841478c41862083102),(172,p 0x2139cd36b96b5084202108),(345,p 0x41ce32b96b5084202108),(1034,p 0x739c64b5ac4210)] ?_
  decide +kernel

theorem step102294 : Forces 17 181 16 [1,3,8,0,0,9,13,15,14,6,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step129231 : Forces 17 181 17 [1,3,8,0,0,9,13,0,14,6,15,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e29062678c41862083102),(4,p 0x42839a85062c6b1431892e5a0e29062278c41862083102),(12,p 0x42839a84e62c6b1431892e520e25062278c41852082902),(8,p 0x2141cd366316318a2a4a0e21061e58841842082102),(4,p 0x10738c98c59121071a2108),(2,p 0x1073863182108162108)] ?_
  decide +kernel

theorem step129232 : Forces 17 181 17 [1,3,8,16,0,9,13,0,14,6,15,0,10,0,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141cd426b16358a18c49729071283111ca40c51862883142),(750,p 0x2141cd366316318a2a4a0e21061e2948),(167,p 0x850734d98c59321071a2948)] ?_
  decide +kernel

theorem step156000 : Forces 17 181 18 [1,3,8,0,16,9,13,0,14,6,15,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step156001 : Forces 17 181 18 [1,3,8,17,16,9,13,0,14,6,15,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step172178 : Forces 17 181 19 [1,3,8,0,16,9,13,17,14,6,15,0,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step172179 : Forces 17 181 19 [1,3,8,18,16,9,13,17,14,6,15,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 8 30 ?_
  decide +kernel

theorem step172180 : Forces 17 181 19 [1,3,8,0,16,9,13,17,14,6,15,18,10,0,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step172181 : Forces 17 181 19 [1,3,8,0,16,9,13,17,14,6,15,0,10,18,5,2] [] Required := by
  refine collision 4 6 13 16 25 ?_
  decide +kernel

theorem step156002 : Forces 17 181 18 [1,3,8,0,16,9,13,17,14,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172180⟩, True.intro⟩, step172181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156003 : Forces 17 181 18 [1,3,8,0,16,9,13,0,14,6,15,17,10,0,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step156004 : Forces 17 181 18 [1,3,8,0,16,9,13,0,14,6,15,0,10,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step129233 : Forces 17 181 17 [1,3,8,0,16,9,13,0,14,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156003⟩, True.intro⟩, step156004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129234 : Forces 17 181 17 [1,3,8,0,0,9,13,16,14,6,15,0,10,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x42839a84e62c6b1435892278c41862083102),(1072,p 0x2141cd366b16318a1e58841842082102),(357,p 0xc630294a)] ?_
  decide +kernel

theorem step129235 : Forces 17 181 17 [1,3,8,0,0,9,13,0,14,6,15,16,10,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0e690730839641ca325a0e2d062678e41872083902),(1,p 0x2141cd2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step129236 : Forces 17 181 17 [1,3,8,0,0,9,13,0,14,6,15,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102295 : Forces 17 181 16 [1,3,8,0,0,9,13,0,14,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129232⟩, step129233⟩, True.intro⟩, True.intro⟩, step129234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129235⟩, True.intro⟩, step129236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129237 : Forces 17 181 17 [1,3,8,0,0,9,13,0,14,6,0,15,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step129238 : Forces 17 181 17 [1,3,8,16,0,9,13,0,14,6,0,15,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a18b497290712830f18a40c51852882942)] ?_
  decide +kernel

theorem step129239 : Forces 17 181 17 [1,3,8,0,16,9,13,0,14,6,0,15,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step129240 : Forces 17 181 17 [1,3,8,0,0,9,13,16,14,6,0,15,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x85073483986cd5a862d22d682268c41852082902),(527,p 0x85073483986cd5a862d22d681e68a41852082902),(526,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step129241 : Forces 17 181 17 [1,3,8,0,0,9,13,0,14,6,16,15,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129242 : Forces 17 181 17 [1,3,8,0,0,9,13,0,14,6,0,15,10,16,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad431692a520e25061e68a41852082902),(1,p 0x2e5ad42108162108),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step102296 : Forces 17 181 16 [1,3,8,0,0,9,13,0,14,6,0,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step129237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129238⟩, step129239⟩, True.intro⟩, True.intro⟩, step129240⟩, True.intro⟩, True.intro⟩, step129241⟩, True.intro⟩, True.intro⟩, step129242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102297 : Forces 17 181 16 [1,3,8,0,0,9,13,0,14,6,0,0,10,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step81901 : Forces 17 181 15 [1,3,8,0,0,9,13,0,14,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102292⟩, step102293⟩, True.intro⟩, True.intro⟩, step102294⟩, True.intro⟩, True.intro⟩, step102295⟩, step102296⟩, True.intro⟩, step102297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81902 : Forces 17 181 15 [1,3,8,0,0,9,13,0,0,6,14,0,10,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x8507350a0c590628db25a0e2d062a88e41872083902),(371,p 0x850734d9ac58c628baa420e21061e58841842082102),(370,p 0x850734d98c58c628baa420e21061e58841842082102)] ?_
  decide +kernel

theorem step102298 : Forces 17 181 16 [1,3,8,0,0,9,13,0,0,6,0,14,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step102299 : Forces 17 181 16 [1,3,8,15,0,9,13,0,0,6,0,14,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc3a6ad465729071483111ca40c51862883142),(1,p 0x42839a6cc5a8baa420e21061a2948)] ?_
  decide +kernel

theorem step102300 : Forces 17 181 16 [1,3,8,0,15,9,13,0,0,6,0,14,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step129243 : Forces 17 181 17 [1,3,8,0,0,9,13,15,0,6,0,14,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129244 : Forces 17 181 17 [1,3,8,16,0,9,13,15,0,6,0,14,10,0,5,2] [] Required := by
  refine collision 2 4 11 13 24 ?_
  decide +kernel

theorem step129245 : Forces 17 181 17 [1,3,8,0,16,9,13,15,0,6,0,14,10,0,5,2] [] Required := by
  refine priced 10001 [(175,p 0x10a0e69073109cb51b2d2814938a49878c41862083102),(527,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(175,p 0x42839a39cc3662d45ca4a058841842082102),(1228,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step129246 : Forces 17 181 17 [1,3,8,0,0,9,13,15,16,6,0,14,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129247 : Forces 17 181 17 [1,3,8,0,0,9,13,15,0,6,16,14,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129248 : Forces 17 181 17 [1,3,8,0,0,9,13,15,0,6,0,14,10,16,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(1666,p 0x2e5ad429291a2108)] ?_
  decide +kernel

theorem step102301 : Forces 17 181 16 [1,3,8,0,0,9,13,15,0,6,0,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step129243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129244⟩, step129245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129246⟩, True.intro⟩, step129247⟩, True.intro⟩, True.intro⟩, step129248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129249 : Forces 17 181 17 [1,3,8,0,0,9,13,0,15,6,0,14,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step129250 : Forces 17 181 17 [1,3,8,16,0,9,13,0,15,6,0,14,10,0,5,2] [] Required := by
  refine collision 2 4 11 13 24 ?_
  decide +kernel

theorem step129251 : Forces 17 181 17 [1,3,8,0,16,9,13,0,15,6,0,14,10,0,5,2] [] Required := by
  refine priced 10000 [(112,p 0x2141cd20e621416a1ab4992d0714830941478e41872083902),(787,p 0x2141cd20e61b356a18b497290712830841468c41852082902),(337,p 0x10738b96b5084202108),(225,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129252 : Forces 17 181 17 [1,3,8,0,0,9,13,16,15,6,0,14,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a862d22d682268a41852082902)] ?_
  decide +kernel

theorem step129253 : Forces 17 181 17 [1,3,8,0,0,9,13,0,15,6,16,14,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129254 : Forces 17 181 17 [1,3,8,0,0,9,13,0,15,6,0,14,10,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102302 : Forces 17 181 16 [1,3,8,0,0,9,13,0,15,6,0,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step129249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129250⟩, step129251⟩, True.intro⟩, True.intro⟩, step129252⟩, True.intro⟩, True.intro⟩, step129253⟩, True.intro⟩, True.intro⟩, step129254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102303 : Forces 17 181 16 [1,3,8,0,0,9,13,0,0,6,15,14,10,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42839a41cc20e590728db2620e2d062a88e41872083902),(238,p 0x42839a41cc20e590728db25a0e2d062688e41872083902),(635,p 0x850734baa420e21061e58841842082102),(79,p 0x839c55121071a2108)] ?_
  decide +kernel

theorem step102304 : Forces 17 181 16 [1,3,8,0,0,9,13,0,0,6,0,14,10,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step81903 : Forces 17 181 15 [1,3,8,0,0,9,13,0,0,6,0,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step102298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102299⟩, step102300⟩, True.intro⟩, True.intro⟩, step102301⟩, step102302⟩, True.intro⟩, step102303⟩, True.intro⟩, True.intro⟩, step102304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81904 : Forces 17 181 15 [1,3,8,0,0,9,13,0,0,6,0,0,10,14,5,2] [] Required := by
  refine priced 10002 [(283,p 0x216cd5a8baa4a0e21061e68c41852082902),(472,p 0x216cc5a8baa4a0e21061e58841842082102),(283,p 0x1d64b5a8aaa420e21061e58841842082102),(94,p 0xdae5ad455121071a58841842082102),(283,p 0xdae5ad455121071a48841842082102),(1793,p 0x32b96b51521081a2108)] ?_
  decide +kernel

theorem step65581 : Forces 17 181 14 [1,3,8,0,0,9,13,0,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81898⟩, step81899⟩, True.intro⟩, True.intro⟩, step81900⟩, step81901⟩, True.intro⟩, step81902⟩, step81903⟩, True.intro⟩, step81904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81905 : Forces 17 181 15 [1,3,8,0,0,9,0,13,0,6,0,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step81906 : Forces 17 181 15 [1,3,8,14,0,9,0,13,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(233,p 0x850734eb66ad45ca4a0990730f18a40a51852882942),(697,p 0x10a0e69b64c5a8b94941120e61a2948),(698,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step81907 : Forces 17 181 15 [1,3,8,0,14,9,0,13,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8507350ba6ad464b4a0a94730839468c41862083102),(834,p 0xe738c96b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step102305 : Forces 17 181 16 [1,3,8,0,0,9,14,13,0,6,0,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102306 : Forces 17 181 16 [1,3,8,15,0,9,14,13,0,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step129255 : Forces 17 181 17 [1,3,8,0,15,9,14,13,0,6,0,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a3262502d2714930949478c41862083102),(4,p 0x2141cd4309ab5192d2816938a49878c41862083102),(12,p 0x2141cd42e9ab5192d2814938949878c41852082902),(8,p 0x10a0e69b64c5a8b94940949c58841842082102),(4,p 0x41ce32c96b50a4a42108),(2,p 0x10738c96b5894a42108)] ?_
  decide +kernel

theorem step129256 : Forces 17 181 17 [1,3,8,16,15,9,14,13,0,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step129257 : Forces 17 181 17 [1,3,8,0,15,9,14,13,16,6,0,0,10,0,5,2] [] Required := by
  refine priced 25 [(2,p 0x42839a85b356a18b48b5a068c41852082902),(1,p 0x2141cd36c98b50b5a458841842082102),(1,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step156005 : Forces 17 181 18 [1,3,8,0,15,9,14,13,0,6,16,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156006 : Forces 17 181 18 [1,3,8,17,15,9,14,13,0,6,16,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step156007 : Forces 17 181 18 [1,3,8,0,15,9,14,13,17,6,16,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156008 : Forces 17 181 18 [1,3,8,0,15,9,14,13,0,6,16,17,10,0,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step156009 : Forces 17 181 18 [1,3,8,0,15,9,14,13,0,6,16,0,10,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step129258 : Forces 17 181 17 [1,3,8,0,15,9,14,13,0,6,16,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156007⟩, True.intro⟩, True.intro⟩, step156008⟩, True.intro⟩, step156009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129259 : Forces 17 181 17 [1,3,8,0,15,9,14,13,0,6,0,16,10,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(1539,p 0x1ce70b5ac4a52),(769,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129260 : Forces 17 181 17 [1,3,8,0,15,9,14,13,0,6,0,0,10,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102307 : Forces 17 181 16 [1,3,8,0,15,9,14,13,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129257⟩, True.intro⟩, step129258⟩, step129259⟩, True.intro⟩, step129260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102308 : Forces 17 181 16 [1,3,8,0,0,9,14,13,15,6,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step129261 : Forces 17 181 17 [1,3,8,0,0,9,14,13,0,6,15,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129262 : Forces 17 181 17 [1,3,8,16,0,9,14,13,0,6,15,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step156010 : Forces 17 181 18 [1,3,8,0,16,9,14,13,0,6,15,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156011 : Forces 17 181 18 [1,3,8,17,16,9,14,13,0,6,15,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step156012 : Forces 17 181 18 [1,3,8,0,16,9,14,13,17,6,15,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156013 : Forces 17 181 18 [1,3,8,0,16,9,14,13,0,6,15,17,10,0,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step156014 : Forces 17 181 18 [1,3,8,0,16,9,14,13,0,6,15,0,10,17,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step129263 : Forces 17 181 17 [1,3,8,0,16,9,14,13,0,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156012⟩, True.intro⟩, True.intro⟩, step156013⟩, True.intro⟩, step156014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129264 : Forces 17 181 17 [1,3,8,0,0,9,14,13,16,6,15,0,10,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42839a84d62c6b1431892268c41852082902),(666,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step156015 : Forces 17 181 18 [1,3,8,0,0,9,14,13,0,6,15,16,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156016 : Forces 17 181 18 [1,3,8,17,0,9,14,13,0,6,15,16,10,0,5,2] [] Required := by
  refine priced 5000 [(263,p 0x850734839839cb325a5029271293111ca40c51862883142),(395,p 0x2141cd2e525025271e2948)] ?_
  decide +kernel

theorem step156017 : Forces 17 181 18 [1,3,8,0,17,9,14,13,0,6,15,16,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step156018 : Forces 17 181 18 [1,3,8,0,0,9,14,13,17,6,15,16,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156019 : Forces 17 181 18 [1,3,8,0,0,9,14,13,0,6,15,16,10,17,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step129265 : Forces 17 181 17 [1,3,8,0,0,9,14,13,0,6,15,16,10,0,5,2] [] Required := by
  refine splitGap ?_ step156015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156016⟩, step156017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129266 : Forces 17 181 17 [1,3,8,0,0,9,14,13,0,6,15,0,10,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102309 : Forces 17 181 16 [1,3,8,0,0,9,14,13,0,6,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129262⟩, step129263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129264⟩, True.intro⟩, True.intro⟩, step129265⟩, True.intro⟩, step129266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129267 : Forces 17 181 17 [1,3,8,0,0,9,14,13,0,6,0,15,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129268 : Forces 17 181 17 [1,3,8,16,0,9,14,13,0,6,0,15,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step129269 : Forces 17 181 17 [1,3,8,0,16,9,14,13,0,6,0,15,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step129270 : Forces 17 181 17 [1,3,8,0,0,9,14,13,16,6,0,15,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x85073483986cd5a862d22d682268c41852082902),(527,p 0x85073483986cd5a862d22d681e68a41852082902),(526,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step156020 : Forces 17 181 18 [1,3,8,0,0,9,14,13,0,6,16,15,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156021 : Forces 17 181 18 [1,3,8,17,0,9,14,13,0,6,16,15,10,0,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step172182 : Forces 17 181 19 [1,3,8,0,17,9,14,13,0,6,16,15,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172183 : Forces 17 181 19 [1,3,8,18,17,9,14,13,0,6,16,15,10,0,5,2] [] Required := by
  refine collision 0 5 9 13 47 ?_
  decide +kernel

theorem step172184 : Forces 17 181 19 [1,3,8,0,17,9,14,13,18,6,16,15,10,0,5,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step172185 : Forces 17 181 19 [1,3,8,0,17,9,14,13,0,6,16,15,10,18,5,2] [] Required := by
  refine collision 11 13 13 16 25 ?_
  decide +kernel

theorem step156022 : Forces 17 181 18 [1,3,8,0,17,9,14,13,0,6,16,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step172182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156023 : Forces 17 181 18 [1,3,8,0,0,9,14,13,17,6,16,15,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156024 : Forces 17 181 18 [1,3,8,0,0,9,14,13,0,6,16,15,10,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step129271 : Forces 17 181 17 [1,3,8,0,0,9,14,13,0,6,16,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step156020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156021⟩, step156022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129272 : Forces 17 181 17 [1,3,8,0,0,9,14,13,0,6,0,15,10,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102310 : Forces 17 181 16 [1,3,8,0,0,9,14,13,0,6,0,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step129267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129268⟩, step129269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129270⟩, True.intro⟩, step129271⟩, True.intro⟩, True.intro⟩, step129272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102311 : Forces 17 181 16 [1,3,8,0,0,9,14,13,0,6,0,0,10,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x36c98b51529281e48841842082102)] ?_
  decide +kernel

theorem step81908 : Forces 17 181 15 [1,3,8,0,0,9,14,13,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102306⟩, step102307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102308⟩, True.intro⟩, step102309⟩, step102310⟩, True.intro⟩, step102311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81909 : Forces 17 181 15 [1,3,8,0,0,9,0,13,14,6,0,0,10,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x8507350b66ad4316916b41528e62268c41862083102),(1,p 0x8507350b66ad4316916b41528e62268c41852082902),(2,p 0x8507350b66ad4316916b41524e62268a41852082902),(2,p 0x42839a6d9316a16b49120e61e58841842082102),(2,p 0xe738c96b58739c294a)] ?_
  decide +kernel

theorem step102312 : Forces 17 181 16 [1,3,8,0,0,9,0,13,0,6,14,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step102313 : Forces 17 181 16 [1,3,8,15,0,9,0,13,0,6,14,0,10,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42839a84d62c6b1464b4a0a92731118a40c51862883142),(666,p 0x850734d98c58c628a94941120e61a2948)] ?_
  decide +kernel

theorem step129273 : Forces 17 181 17 [1,3,8,0,15,9,0,13,0,6,14,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step129274 : Forces 17 181 17 [1,3,8,16,15,9,0,13,0,6,14,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step156025 : Forces 17 181 18 [1,3,8,0,15,9,16,13,0,6,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156026 : Forces 17 181 18 [1,3,8,17,15,9,16,13,0,6,14,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 8 29 ?_
  decide +kernel

theorem step172186 : Forces 17 181 19 [1,3,8,0,15,9,16,13,17,6,14,0,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step172187 : Forces 17 181 19 [1,3,8,18,15,9,16,13,17,6,14,0,10,0,5,2] [] Required := by
  refine collision 2 6 7 11 50 ?_
  decide +kernel

theorem step172188 : Forces 17 181 19 [1,3,8,0,15,9,16,13,17,6,14,18,10,0,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step172189 : Forces 17 181 19 [1,3,8,0,15,9,16,13,17,6,14,0,10,18,5,2] [] Required := by
  refine collision 5 7 13 16 25 ?_
  decide +kernel

theorem step156027 : Forces 17 181 18 [1,3,8,0,15,9,16,13,17,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172188⟩, True.intro⟩, step172189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156028 : Forces 17 181 18 [1,3,8,0,15,9,16,13,0,6,14,17,10,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce5992d2814938949868c41862083102),(1667,p 0xe7384a52)] ?_
  decide +kernel

theorem step156029 : Forces 17 181 18 [1,3,8,0,15,9,16,13,0,6,14,0,10,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step129275 : Forces 17 181 17 [1,3,8,0,15,9,16,13,0,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156027⟩, True.intro⟩, True.intro⟩, step156028⟩, True.intro⟩, step156029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129276 : Forces 17 181 17 [1,3,8,0,15,9,0,13,16,6,14,0,10,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(588,p 0x850734d9ac58c628890730739458841842082102),(589,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step129277 : Forces 17 181 17 [1,3,8,0,15,9,0,13,0,6,14,16,10,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(263,p 0x10a0e690730739664b4a0a92730839468c41862083102),(527,p 0xe73839ce)] ?_
  decide +kernel

theorem step129278 : Forces 17 181 17 [1,3,8,0,15,9,0,13,0,6,14,0,10,16,5,2] [] Required := by
  refine priced 10005 [(455,p 0x84e62c6b1464b4a0a92730839468c41862083102),(909,p 0x6cc62c63145ca4a0890730739458841842082102),(909,p 0x18c6094a439ce),(454,p 0xc63039ce)] ?_
  decide +kernel

theorem step102314 : Forces 17 181 16 [1,3,8,0,15,9,0,13,0,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129274⟩, True.intro⟩, True.intro⟩, step129275⟩, True.intro⟩, step129276⟩, True.intro⟩, True.intro⟩, step129277⟩, True.intro⟩, step129278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129279 : Forces 17 181 17 [1,3,8,0,0,9,15,13,0,6,14,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129280 : Forces 17 181 17 [1,3,8,16,0,9,15,13,0,6,14,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 8 28 ?_
  decide +kernel

theorem step156030 : Forces 17 181 18 [1,3,8,0,16,9,15,13,0,6,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156031 : Forces 17 181 18 [1,3,8,17,16,9,15,13,0,6,14,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 28 ?_
  decide +kernel

theorem step156032 : Forces 17 181 18 [1,3,8,0,16,9,15,13,17,6,14,0,10,0,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step156033 : Forces 17 181 18 [1,3,8,0,16,9,15,13,0,6,14,17,10,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step156034 : Forces 17 181 18 [1,3,8,0,16,9,15,13,0,6,14,0,10,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129281 : Forces 17 181 17 [1,3,8,0,16,9,15,13,0,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156032⟩, True.intro⟩, True.intro⟩, step156033⟩, True.intro⟩, step156034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156035 : Forces 17 181 18 [1,3,8,0,0,9,15,13,16,6,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step156036 : Forces 17 181 18 [1,3,8,17,0,9,15,13,16,6,14,0,10,0,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step172190 : Forces 17 181 19 [1,3,8,0,17,9,15,13,16,6,14,0,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step172191 : Forces 17 181 19 [1,3,8,18,17,9,15,13,16,6,14,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 35 ?_
  decide +kernel

theorem step172192 : Forces 17 181 19 [1,3,8,0,17,9,15,13,16,6,14,18,10,0,5,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step172193 : Forces 17 181 19 [1,3,8,0,17,9,15,13,16,6,14,0,10,18,5,2] [] Required := by
  refine collision 7 10 12 16 35 ?_
  decide +kernel

theorem step156037 : Forces 17 181 18 [1,3,8,0,17,9,15,13,16,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172192⟩, True.intro⟩, step172193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156038 : Forces 17 181 18 [1,3,8,0,0,9,15,13,16,6,14,17,10,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step156039 : Forces 17 181 18 [1,3,8,0,0,9,15,13,16,6,14,0,10,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129282 : Forces 17 181 17 [1,3,8,0,0,9,15,13,16,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156036⟩, step156037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156038⟩, True.intro⟩, step156039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129283 : Forces 17 181 17 [1,3,8,0,0,9,15,13,0,6,14,16,10,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141cd20e61072c73946cc4a05a4e29262278c41862083102),(208,p 0x10a0e690730739664b4a0524e25262268c41862083102),(417,p 0x10a0e69729281e58841842082102)] ?_
  decide +kernel

theorem step129284 : Forces 17 181 17 [1,3,8,0,0,9,15,13,0,6,14,0,10,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b318b18c51729281e58841842082102),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step102315 : Forces 17 181 16 [1,3,8,0,0,9,15,13,0,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129280⟩, step129281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129282⟩, True.intro⟩, True.intro⟩, step129283⟩, True.intro⟩, step129284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102316 : Forces 17 181 16 [1,3,8,0,0,9,0,13,15,6,14,0,10,0,5,2] [] Required := by
  refine priced 9997 [(187,p 0x42839a85062c7314358918c41728e62678c41862083102),(280,p 0x2141cd426b16358a18c49528e62268c41862083102),(841,p 0x10a0e69b358b18c51120e61e58841842082102),(561,p 0x739c294a)] ?_
  decide +kernel

theorem step102317 : Forces 17 181 16 [1,3,8,0,0,9,0,13,0,6,14,15,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e60e72cc96941524e62268c41852082902)] ?_
  decide +kernel

theorem step102318 : Forces 17 181 16 [1,3,8,0,0,9,0,13,0,6,14,0,10,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step81910 : Forces 17 181 15 [1,3,8,0,0,9,0,13,0,6,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102313⟩, step102314⟩, True.intro⟩, step102315⟩, True.intro⟩, step102316⟩, True.intro⟩, True.intro⟩, step102317⟩, True.intro⟩, step102318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81911 : Forces 17 181 15 [1,3,8,0,0,9,0,13,0,6,0,14,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x850734839874d5a8c96941524e62268c41852082902)] ?_
  decide +kernel

theorem step81912 : Forces 17 181 15 [1,3,8,0,0,9,0,13,0,6,0,0,10,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b64c5a8a94941120e61a58841842082102),(1,p 0x192d6b12948739c294a)] ?_
  decide +kernel

theorem step65582 : Forces 17 181 14 [1,3,8,0,0,9,0,13,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81906⟩, step81907⟩, True.intro⟩, step81908⟩, True.intro⟩, step81909⟩, True.intro⟩, step81910⟩, step81911⟩, True.intro⟩, step81912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65583 : Forces 17 181 14 [1,3,8,0,0,9,0,0,13,6,0,0,10,0,5,2] [] Required := by
  refine priced 9996 [(508,p 0x10a0e6a174d5a86ad25d528e62278c41862083102),(170,p 0x10a0e69d6cc5a85ad255320e61e58841842082102),(169,p 0x10a0e69b6cc5a85ad255320e61e58841842082102),(339,p 0x10a0e69b64c5a85ad255120e61e58841842082102),(678,p 0x39ce325ad644739c294a)] ?_
  decide +kernel

theorem step65584 : Forces 17 181 14 [1,3,8,0,0,9,0,0,0,6,13,0,10,0,5,2] [] Required := by
  refine priced 10005 [(67,p 0x10a0e6a1418b20c51b6d72ce62a88e41872083902),(66,p 0x10a0e6a1398b1ac51b5d728e62278c41862083102),(334,p 0x10a0e6a1398b1ac5195d528e62278c41862083102),(733,p 0x10a0e69b358b18c51755120e61e58841842082102),(600,p 0x39ce18c61344739c294a)] ?_
  decide +kernel

theorem step65585 : Forces 17 181 14 [1,3,8,0,0,9,0,0,0,6,0,13,10,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0e69073109cb51b65528e62278c41862083102),(645,p 0x10a0e690730d9ab51955524e62268a41852082902),(322,p 0x2239ce)] ?_
  decide +kernel

theorem step65586 : Forces 17 181 14 [1,3,8,0,0,9,0,0,0,6,0,0,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64d11ce7162108)] ?_
  decide +kernel

theorem step44906 : Forces 17 181 13 [1,3,8,0,0,9,0,0,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step65578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65579⟩, step65580⟩, True.intro⟩, step65581⟩, step65582⟩, step65583⟩, True.intro⟩, step65584⟩, step65585⟩, True.intro⟩, step65586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23978 : Forces 17 181 12 [1,3,8,0,0,9,0,0,0,6,0,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step44906
  decide +kernel

theorem step9831 : Forces 17 181 11 [1,3,8,0,0,9,0,0,0,6,0,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step23978
  decide +kernel

theorem step9832 : Forces 17 181 11 [1,3,8,0,0,9,0,0,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad64d11ce7162108)] ?_
  decide +kernel

theorem step9833 : Forces 17 181 11 [1,3,8,0,0,0,9,0,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51964b41caa678c41862083102),(4,p 0x430c309ab5195cb41caa278c41862083102),(12,p 0x430c2e9ab5195ca41c9a278c41852082902),(8,p 0x430b6c98b51754941c89e58841842082102),(4,p 0x42db2c96b51544841c79a2108),(2,p 0x42db25ad64c84206962108)] ?_
  decide +kernel

theorem step9834 : Forces 17 181 11 [1,3,8,10,0,0,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x218618505a8db25a0e5d51ca40e51872883942),(129,p 0x2186184e5a8db25a0e5511ca40e51862883142),(42,p 0x2186174d5a8cae520e4d11ca40c51862883142),(428,p 0x218616cd5a8cae520e4d118a40c51852882942),(256,p 0x8616d9316a2ea9083913c52902946),(43,p 0x10badb262d4555210722314a),(299,p 0x10b6cae5ad455121071e294a),(171,p 0xeb6631821081a294a)] ?_
  decide +kernel

theorem step65587 : Forces 17 181 14 [1,3,8,0,10,0,9,0,0,6,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e54931478c41862083102),(4,p 0x2186184d5a8cae5a0e54831478c41862083102),(12,p 0x2186174d5a8cae520e4c831478c41852082902),(8,p 0x2185b64c5a8baa4a0e44731458841842082102),(4,p 0x216d964b5a8aa2420e3c63142108),(2,p 0x85b64b5ac99084063182108)] ?_
  decide +kernel

theorem step65588 : Forces 17 181 14 [1,3,8,13,10,0,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad46592d072a498a1cc40c61863083182),(4,p 0x10c30c26ad46572d072a418a1cc40c61863083182),(12,p 0x430c2e9ab5195ca41c99062873103186),(8,p 0x10c2db262d45d5250722398a),(4,p 0x10b6cb25ad455121071e318a),(2,p 0x42db25ad64c8420318c)] ?_
  decide +kernel

theorem step65589 : Forces 17 181 14 [1,3,8,0,10,13,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(303,p 0x10c30c282d46d92d0714830a41488e41872083902),(61,p 0x10c30c27ad46d92d0714830a41488e41872083902),(242,p 0x10c30b66ad4657290712830841478c41862083102),(667,p 0x42db2b96b51544841c2108),(424,p 0x75b318c264210)] ?_
  decide +kernel

end Pure17L181
