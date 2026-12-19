import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6082 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step6083 : Forces 15 137 11 [1,3,10,0,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14068 : Forces 15 137 12 [1,3,0,10,9,0,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d54c8314398834518828c2),(2,p 0xeae5a92553447314318824418820c2),(2,p 0x5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step14069 : Forces 15 137 12 [1,3,11,10,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14070 : Forces 15 137 12 [1,3,0,10,9,11,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x75d39492ea94730939441c834618830c2),(322,p 0x75d39492ea92730939441c834618830c2),(323,p 0x3ab94a4954c839839ca2c418820c2)] ?_
  decide +kernel

theorem step25054 : Forces 15 137 13 [1,3,0,10,9,0,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25055 : Forces 15 137 13 [1,3,12,10,9,0,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25056 : Forces 15 137 13 [1,3,0,10,9,12,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x3ae9ca4972907128309414420834618830c2),(166,p 0xeb25a9254941c4a0c2c518828c2),(167,p 0x5d5294926420e1c318818c2),(333,p 0x4210)] ?_
  decide +kernel

theorem step37342 : Forces 15 137 15 [1,3,0,10,9,0,11,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37343 : Forces 15 137 15 [1,3,14,10,9,0,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step37344 : Forces 15 137 15 [1,3,0,10,9,14,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step41508 : Forces 15 137 17 [1,3,0,10,9,0,11,12,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41509 : Forces 15 137 17 [1,3,16,10,9,0,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42351 : Forces 15 137 18 [1,3,0,10,9,16,11,12,6,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42352 : Forces 15 137 18 [1,3,17,10,9,16,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42353 : Forces 15 137 18 [1,3,0,10,9,16,11,12,6,14,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41510 : Forces 15 137 17 [1,3,0,10,9,16,11,12,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41511 : Forces 15 137 17 [1,3,0,10,9,0,11,12,6,14,16,8,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step39878 : Forces 15 137 16 [1,3,0,10,9,0,11,12,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41509⟩, True.intro⟩, True.intro⟩, step41510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37345 : Forces 15 137 15 [1,3,0,10,9,0,11,12,6,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39878
  decide +kernel

theorem step37346 : Forces 15 137 15 [1,3,0,10,9,0,11,12,6,0,14,8,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step33039 : Forces 15 137 14 [1,3,0,10,9,0,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37343⟩, True.intro⟩, True.intro⟩, step37344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37345⟩, step37346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25057 : Forces 15 137 13 [1,3,0,10,9,0,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33039
  decide +kernel

theorem step37347 : Forces 15 137 15 [1,3,0,10,9,0,11,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37348 : Forces 15 137 15 [1,3,14,10,9,0,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37349 : Forces 15 137 15 [1,3,0,10,9,14,11,0,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b9483894184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2),(741,p 0x4210)] ?_
  decide +kernel

theorem step37350 : Forces 15 137 15 [1,3,0,10,9,0,11,14,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d24c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step37351 : Forces 15 137 15 [1,3,0,10,9,0,11,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33040 : Forces 15 137 14 [1,3,0,10,9,0,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37348⟩, True.intro⟩, True.intro⟩, step37349⟩, True.intro⟩, step37350⟩, True.intro⟩, True.intro⟩, step37351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25058 : Forces 15 137 13 [1,3,0,10,9,0,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33040
  decide +kernel

theorem step25059 : Forces 15 137 13 [1,3,0,10,9,0,11,0,6,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e4c9314398834518828c2),(1,p 0x172949264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step14071 : Forces 15 137 12 [1,3,0,10,9,0,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25055⟩, True.intro⟩, True.intro⟩, step25056⟩, True.intro⟩, step25057⟩, True.intro⟩, step25058⟩, step25059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25060 : Forces 15 137 13 [1,3,0,10,9,0,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step25061 : Forces 15 137 13 [1,3,12,10,9,0,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37352 : Forces 15 137 15 [1,3,0,10,9,12,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37353 : Forces 15 137 15 [1,3,14,10,9,12,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step37354 : Forces 15 137 15 [1,3,0,10,9,12,14,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step37355 : Forces 15 137 15 [1,3,0,10,9,12,0,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37356 : Forces 15 137 15 [1,3,0,10,9,12,0,11,6,0,14,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c739839ca24418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step33041 : Forces 15 137 14 [1,3,0,10,9,12,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37354⟩, True.intro⟩, True.intro⟩, step37355⟩, step37356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25062 : Forces 15 137 13 [1,3,0,10,9,12,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33041
  decide +kernel

theorem step37357 : Forces 15 137 15 [1,3,0,10,9,0,12,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37358 : Forces 15 137 15 [1,3,14,10,9,0,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step37359 : Forces 15 137 15 [1,3,0,10,9,14,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step41512 : Forces 15 137 17 [1,3,0,10,9,0,12,11,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41513 : Forces 15 137 17 [1,3,16,10,9,0,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42514 : Forces 15 137 19 [1,3,0,10,9,16,12,11,6,14,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42515 : Forces 15 137 19 [1,3,18,10,9,16,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step42516 : Forces 15 137 19 [1,3,0,10,9,16,12,11,6,14,18,8,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42354 : Forces 15 137 18 [1,3,0,10,9,16,12,11,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41514 : Forces 15 137 17 [1,3,0,10,9,16,12,11,6,14,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step42354
  decide +kernel

theorem step41515 : Forces 15 137 17 [1,3,0,10,9,0,12,11,6,14,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39879 : Forces 15 137 16 [1,3,0,10,9,0,12,11,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41513⟩, True.intro⟩, True.intro⟩, step41514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37360 : Forces 15 137 15 [1,3,0,10,9,0,12,11,6,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39879
  decide +kernel

theorem step37361 : Forces 15 137 15 [1,3,0,10,9,0,12,11,6,0,14,8,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step33042 : Forces 15 137 14 [1,3,0,10,9,0,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37358⟩, True.intro⟩, True.intro⟩, step37359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37360⟩, step37361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25063 : Forces 15 137 13 [1,3,0,10,9,0,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33042
  decide +kernel

theorem step25064 : Forces 15 137 13 [1,3,0,10,9,0,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3a72d4356916b4154c8314398834518828c2),(769,p 0x2d6b1e318c1c318818c2),(1539,p 0x1e318c)] ?_
  decide +kernel

theorem step25065 : Forces 15 137 13 [1,3,0,10,9,0,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 9999 [(217,p 0x1d394918a4154c9314418834618830c2),(435,p 0x1d354916a4154c831439882c518828c2),(580,p 0xb94a4933c6314318824418820c2),(725,p 0x1e318c)] ?_
  decide +kernel

theorem step14072 : Forces 15 137 12 [1,3,0,10,9,0,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25061⟩, True.intro⟩, True.intro⟩, step25062⟩, step25063⟩, True.intro⟩, True.intro⟩, step25064⟩, step25065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14073 : Forces 15 137 12 [1,3,0,10,9,0,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(244,p 0x74e5a872d25d5549314398834618830c2),(122,p 0x74e5a86ad25d54c8314398834518828c2),(488,p 0x74e5a862d25554c731439882c518828c2),(487,p 0xb5ac99e318c1c318818c2),(976,p 0x89e318c)] ?_
  decide +kernel

theorem step14074 : Forces 15 137 12 [1,3,0,10,9,0,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step6084 : Forces 15 137 11 [1,3,0,10,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14069⟩, True.intro⟩, True.intro⟩, step14070⟩, step14071⟩, step14072⟩, True.intro⟩, step14073⟩, step14074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6085 : Forces 15 137 11 [1,3,0,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72925d528e612729134618830c2),(1,p 0xeba72925d524e612728f34618830c2),(1,p 0x6d529492688e730b1c318818c2),(2,p 0x65529492688e730b1c318818c2)] ?_
  decide +kernel

theorem step14075 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14076 : Forces 15 137 12 [1,3,11,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25066 : Forces 15 137 13 [1,3,0,11,9,0,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25067 : Forces 15 137 13 [1,3,12,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37362 : Forces 15 137 15 [1,3,0,11,9,12,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37363 : Forces 15 137 15 [1,3,14,11,9,12,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a),(2,p 0xeae5a9254941c420c),(2,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step37364 : Forces 15 137 15 [1,3,0,11,9,12,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step37365 : Forces 15 137 15 [1,3,0,11,9,12,10,0,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37366 : Forces 15 137 15 [1,3,0,11,9,12,10,0,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33043 : Forces 15 137 14 [1,3,0,11,9,12,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37364⟩, True.intro⟩, step37365⟩, step37366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25068 : Forces 15 137 13 [1,3,0,11,9,12,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33043
  decide +kernel

theorem step37367 : Forces 15 137 15 [1,3,0,11,9,0,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37368 : Forces 15 137 15 [1,3,14,11,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41516 : Forces 15 137 17 [1,3,0,11,9,14,10,12,6,0,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step41517 : Forces 15 137 17 [1,3,16,11,9,14,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step41518 : Forces 15 137 17 [1,3,0,11,9,14,10,12,6,16,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41519 : Forces 15 137 17 [1,3,0,11,9,14,10,12,6,0,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39880 : Forces 15 137 16 [1,3,0,11,9,14,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41518⟩, step41519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37369 : Forces 15 137 15 [1,3,0,11,9,14,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39880
  decide +kernel

theorem step37370 : Forces 15 137 15 [1,3,0,11,9,0,10,12,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37371 : Forces 15 137 15 [1,3,0,11,9,0,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33044 : Forces 15 137 14 [1,3,0,11,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37368⟩, True.intro⟩, True.intro⟩, step37369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37370⟩, step37371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25069 : Forces 15 137 13 [1,3,0,11,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33044
  decide +kernel

theorem step37372 : Forces 15 137 15 [1,3,0,11,9,0,10,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37373 : Forces 15 137 15 [1,3,14,11,9,0,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41520 : Forces 15 137 17 [1,3,0,11,9,14,10,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41521 : Forces 15 137 17 [1,3,16,11,9,14,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step41522 : Forces 15 137 17 [1,3,0,11,9,14,10,16,6,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step41523 : Forces 15 137 17 [1,3,0,11,9,14,10,0,6,12,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39881 : Forces 15 137 16 [1,3,0,11,9,14,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41522⟩, True.intro⟩, True.intro⟩, step41523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37374 : Forces 15 137 15 [1,3,0,11,9,14,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39881
  decide +kernel

theorem step37375 : Forces 15 137 15 [1,3,0,11,9,0,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step37376 : Forces 15 137 15 [1,3,0,11,9,0,10,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33045 : Forces 15 137 14 [1,3,0,11,9,0,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37373⟩, True.intro⟩, True.intro⟩, step37374⟩, True.intro⟩, step37375⟩, True.intro⟩, True.intro⟩, step37376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25070 : Forces 15 137 13 [1,3,0,11,9,0,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33045
  decide +kernel

theorem step25071 : Forces 15 137 13 [1,3,0,11,9,0,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step14077 : Forces 15 137 12 [1,3,0,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25067⟩, True.intro⟩, True.intro⟩, step25068⟩, True.intro⟩, step25069⟩, True.intro⟩, step25070⟩, step25071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25072 : Forces 15 137 13 [1,3,0,0,9,11,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step25073 : Forces 15 137 13 [1,3,12,0,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25074 : Forces 15 137 13 [1,3,0,12,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step25075 : Forces 15 137 13 [1,3,0,0,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step25076 : Forces 15 137 13 [1,3,0,0,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25077 : Forces 15 137 13 [1,3,0,0,9,11,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14078 : Forces 15 137 12 [1,3,0,0,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25073⟩, step25074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25075⟩, True.intro⟩, step25076⟩, step25077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25078 : Forces 15 137 13 [1,3,0,0,9,0,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step25079 : Forces 15 137 13 [1,3,12,0,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25080 : Forces 15 137 13 [1,3,0,12,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25081 : Forces 15 137 13 [1,3,0,0,9,12,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step25082 : Forces 15 137 13 [1,3,0,0,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step25083 : Forces 15 137 13 [1,3,0,0,9,0,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 6 9 10 14 27 ?_
  decide +kernel

theorem step14079 : Forces 15 137 12 [1,3,0,0,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25079⟩, step25080⟩, True.intro⟩, step25081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25082⟩, step25083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25084 : Forces 15 137 13 [1,3,0,0,9,0,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25085 : Forces 15 137 13 [1,3,12,0,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37377 : Forces 15 137 15 [1,3,0,12,9,0,10,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37378 : Forces 15 137 15 [1,3,14,12,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step41524 : Forces 15 137 17 [1,3,0,12,9,14,10,0,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41525 : Forces 15 137 17 [1,3,16,12,9,14,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x74e5a862d254a41c4a0c),(1667,p 0xb5ac4a10)] ?_
  decide +kernel

theorem step41526 : Forces 15 137 17 [1,3,0,12,9,14,10,16,6,11,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step41527 : Forces 15 137 17 [1,3,0,12,9,14,10,0,6,11,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39882 : Forces 15 137 16 [1,3,0,12,9,14,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41526⟩, True.intro⟩, True.intro⟩, step41527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37379 : Forces 15 137 15 [1,3,0,12,9,14,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39882
  decide +kernel

theorem step41528 : Forces 15 137 17 [1,3,0,12,9,0,10,14,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41529 : Forces 15 137 17 [1,3,16,12,9,0,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step42517 : Forces 15 137 19 [1,3,0,12,9,16,10,14,6,11,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42518 : Forces 15 137 19 [1,3,18,12,9,16,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 30 ?_
  decide +kernel

theorem step42519 : Forces 15 137 19 [1,3,0,12,9,16,10,14,6,11,18,8,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42355 : Forces 15 137 18 [1,3,0,12,9,16,10,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41530 : Forces 15 137 17 [1,3,0,12,9,16,10,14,6,11,0,8,5,2] [] Required := by
  refine advance 8 10 ?_ step42355
  decide +kernel

theorem step41531 : Forces 15 137 17 [1,3,0,12,9,0,10,14,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39883 : Forces 15 137 16 [1,3,0,12,9,0,10,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41529⟩, True.intro⟩, True.intro⟩, step41530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37380 : Forces 15 137 15 [1,3,0,12,9,0,10,14,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39883
  decide +kernel

theorem step37381 : Forces 15 137 15 [1,3,0,12,9,0,10,0,6,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33046 : Forces 15 137 14 [1,3,0,12,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37378⟩, True.intro⟩, True.intro⟩, step37379⟩, True.intro⟩, step37380⟩, True.intro⟩, True.intro⟩, step37381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25086 : Forces 15 137 13 [1,3,0,12,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33046
  decide +kernel

theorem step25087 : Forces 15 137 13 [1,3,0,0,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25088 : Forces 15 137 13 [1,3,0,0,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step25089 : Forces 15 137 13 [1,3,0,0,9,0,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14080 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25085⟩, step25086⟩, True.intro⟩, step25087⟩, True.intro⟩, step25088⟩, True.intro⟩, True.intro⟩, step25089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14081 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,0,11,8,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step6086 : Forces 15 137 11 [1,3,0,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14076⟩, step14077⟩, True.intro⟩, step14078⟩, True.intro⟩, step14079⟩, True.intro⟩, step14080⟩, step14081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14082 : Forces 15 137 12 [1,3,0,0,9,0,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step14083 : Forces 15 137 12 [1,3,11,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25090 : Forces 15 137 13 [1,3,0,11,9,0,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step25091 : Forces 15 137 13 [1,3,12,11,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37382 : Forces 15 137 15 [1,3,0,11,9,12,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37383 : Forces 15 137 15 [1,3,14,11,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step42356 : Forces 15 137 18 [1,3,0,11,9,12,14,10,6,0,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42357 : Forces 15 137 18 [1,3,17,11,9,12,14,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step42520 : Forces 15 137 19 [1,3,0,11,9,12,14,10,6,17,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42521 : Forces 15 137 19 [1,3,18,11,9,12,14,10,6,17,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step42522 : Forces 15 137 19 [1,3,0,11,9,12,14,10,6,17,18,8,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step42358 : Forces 15 137 18 [1,3,0,11,9,12,14,10,6,17,0,8,5,2] [] Required := by
  refine splitGap ?_ step42520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42359 : Forces 15 137 18 [1,3,0,11,9,12,14,10,6,0,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41532 : Forces 15 137 17 [1,3,0,11,9,12,14,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42358⟩, step42359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39884 : Forces 15 137 16 [1,3,0,11,9,12,14,10,6,0,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41532
  decide +kernel

theorem step37384 : Forces 15 137 15 [1,3,0,11,9,12,14,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39884
  decide +kernel

theorem step37385 : Forces 15 137 15 [1,3,0,11,9,12,0,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37386 : Forces 15 137 15 [1,3,0,11,9,12,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c739839ca24418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step33047 : Forces 15 137 14 [1,3,0,11,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37384⟩, True.intro⟩, True.intro⟩, step37385⟩, step37386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25092 : Forces 15 137 13 [1,3,0,11,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33047
  decide +kernel

theorem step37387 : Forces 15 137 15 [1,3,0,11,9,0,12,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37388 : Forces 15 137 15 [1,3,14,11,9,0,12,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step42360 : Forces 15 137 18 [1,3,0,11,9,14,12,10,6,0,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42361 : Forces 15 137 18 [1,3,17,11,9,14,12,10,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step42362 : Forces 15 137 18 [1,3,0,11,9,14,12,10,6,17,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step42523 : Forces 15 137 19 [1,3,0,11,9,14,12,10,6,0,17,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe98a48b520528e34518828c2),(2,p 0x5cb524529024418820c2),(2,p 0x2a52921c318818c2)] ?_
  decide +kernel

theorem step42524 : Forces 15 137 19 [1,3,18,11,9,14,12,10,6,0,17,8,5,2] [] Required := by
  refine collision 1 4 10 14 32 ?_
  decide +kernel

theorem step42525 : Forces 15 137 19 [1,3,0,11,9,14,12,10,6,18,17,8,5,2] [] Required := by
  refine collision 4 7 9 11 35 ?_
  decide +kernel

theorem step42363 : Forces 15 137 18 [1,3,0,11,9,14,12,10,6,0,17,8,5,2] [] Required := by
  refine splitGap ?_ step42523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41533 : Forces 15 137 17 [1,3,0,11,9,14,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42362⟩, step42363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39885 : Forces 15 137 16 [1,3,0,11,9,14,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41533
  decide +kernel

theorem step37389 : Forces 15 137 15 [1,3,0,11,9,14,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39885
  decide +kernel

theorem step37390 : Forces 15 137 15 [1,3,0,11,9,0,12,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37391 : Forces 15 137 15 [1,3,0,11,9,0,12,10,6,0,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33048 : Forces 15 137 14 [1,3,0,11,9,0,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37388⟩, True.intro⟩, True.intro⟩, step37389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37390⟩, step37391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25093 : Forces 15 137 13 [1,3,0,11,9,0,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33048
  decide +kernel

theorem step25094 : Forces 15 137 13 [1,3,0,11,9,0,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3a72d4356916b4154c8314398834518828c2),(769,p 0x2d6b1e318c1c318818c2),(1539,p 0x1e318c)] ?_
  decide +kernel

theorem step25095 : Forces 15 137 13 [1,3,0,11,9,0,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step14084 : Forces 15 137 12 [1,3,0,11,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25091⟩, True.intro⟩, True.intro⟩, step25092⟩, step25093⟩, True.intro⟩, True.intro⟩, step25094⟩, step25095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14085 : Forces 15 137 12 [1,3,0,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41524e612729134618830c2),(1111,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step25096 : Forces 15 137 13 [1,3,0,0,9,0,11,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step25097 : Forces 15 137 13 [1,3,12,0,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25098 : Forces 15 137 13 [1,3,0,12,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25099 : Forces 15 137 13 [1,3,0,0,9,12,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step25100 : Forces 15 137 13 [1,3,0,0,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step25101 : Forces 15 137 13 [1,3,0,0,9,0,11,10,6,0,12,8,5,2] [] Required := by
  refine collision 6 9 10 14 27 ?_
  decide +kernel

theorem step14086 : Forces 15 137 12 [1,3,0,0,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25097⟩, step25098⟩, True.intro⟩, step25099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25100⟩, step25101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14087 : Forces 15 137 12 [1,3,0,0,9,0,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 5003 [(139,p 0x74e5a872d239682ea92628f34618830c2),(139,p 0x74e5a872d231682a990628d2c518828c2),(694,p 0xb5ac78c63091c318818c2),(1250,p 0x3c63182108)] ?_
  decide +kernel

theorem step14088 : Forces 15 137 12 [1,3,0,0,9,0,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a729231482a992628f2c518828c2),(277,p 0x1729492678c628b1c318818c2),(1389,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6087 : Forces 15 137 11 [1,3,0,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14083⟩, step14084⟩, True.intro⟩, step14085⟩, step14086⟩, True.intro⟩, True.intro⟩, step14087⟩, step14088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6088 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,10,0,8,5,2] [] Required := by
  refine priced 10004 [(172,p 0xe9cb50e5a4baaa92628f34618830c2),(173,p 0xe9cb50e5a4baaa92628f34518828c2),(345,p 0xe9cb50e5a4baa990628f2c518828c2),(1034,p 0xb5ac99e68c628b1c318818c2),(345,p 0x113c63182108)] ?_
  decide +kernel

theorem step6089 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2565 : Forces 15 137 10 [1,3,0,0,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step6082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6083⟩, step6084⟩, True.intro⟩, step6085⟩, step6086⟩, step6087⟩, True.intro⟩, step6088⟩, step6089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
