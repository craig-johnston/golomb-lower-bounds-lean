import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8048 : Forces 13 101 7 [1,0,0,0,5,0,3,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step38493 : Forces 13 101 9 [1,6,0,0,5,0,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80688 : Forces 13 101 10 [1,6,8,0,5,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80689 : Forces 13 101 10 [1,6,8,9,5,0,3,0,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step80690 : Forces 13 101 10 [1,6,8,0,5,9,3,0,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step141293 : Forces 13 101 11 [1,6,8,0,5,0,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141294 : Forces 13 101 11 [1,6,8,10,5,0,3,9,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step141295 : Forces 13 101 11 [1,6,8,0,5,10,3,9,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step141296 : Forces 13 101 11 [1,6,8,0,5,0,3,9,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step141297 : Forces 13 101 11 [1,6,8,0,5,0,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80691 : Forces 13 101 10 [1,6,8,0,5,0,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141294⟩, True.intro⟩, step141295⟩, True.intro⟩, True.intro⟩, step141296⟩, True.intro⟩, step141297⟩, True.intro⟩
  decide +kernel

theorem step141298 : Forces 13 101 11 [1,6,8,0,5,0,3,0,9,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step141299 : Forces 13 101 11 [1,6,8,10,5,0,3,0,9,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step141300 : Forces 13 101 11 [1,6,8,0,5,10,3,0,9,4,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step141301 : Forces 13 101 11 [1,6,8,0,5,0,3,10,9,4,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step141302 : Forces 13 101 11 [1,6,8,0,5,0,3,0,9,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step80692 : Forces 13 101 10 [1,6,8,0,5,0,3,0,9,4,0,2] [] Required := by
  refine splitGap ?_ step141298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141299⟩, True.intro⟩, step141300⟩, True.intro⟩, step141301⟩, True.intro⟩, True.intro⟩, step141302⟩, True.intro⟩
  decide +kernel

theorem step80693 : Forces 13 101 10 [1,6,8,0,5,0,3,0,0,4,9,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step38494 : Forces 13 101 9 [1,6,8,0,5,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80689⟩, True.intro⟩, step80690⟩, True.intro⟩, step80691⟩, step80692⟩, True.intro⟩, step80693⟩, True.intro⟩
  decide +kernel

theorem step38495 : Forces 13 101 9 [1,6,0,8,5,0,3,0,0,4,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8cae520e44831439882c518828c2),(527,p 0x64c5a8caa520e44831439882c518828c2),(526,p 0x64c5a8aa2420e3c631418c6)] ?_
  decide +kernel

theorem step38496 : Forces 13 101 9 [1,6,0,0,5,8,3,0,0,4,0,2] [] Required := by
  refine priced 10003 [(217,p 0x64c5a8cb2620e31061482913c718838c2),(218,p 0x64c5a8cb2620e29061282913c718838c2),(1087,p 0x19316a2a890838b1c318818c2),(217,p 0xc98b51521081618c6)] ?_
  decide +kernel

theorem step80694 : Forces 13 101 10 [1,6,0,0,5,0,3,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step141303 : Forces 13 101 11 [1,6,9,0,5,0,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141304 : Forces 13 101 11 [1,6,9,10,5,0,3,8,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141305 : Forces 13 101 11 [1,6,9,0,5,10,3,8,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141306 : Forces 13 101 11 [1,6,9,0,5,0,3,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step141307 : Forces 13 101 11 [1,6,9,0,5,0,3,8,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step80695 : Forces 13 101 10 [1,6,9,0,5,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141304⟩, True.intro⟩, step141305⟩, True.intro⟩, True.intro⟩, step141306⟩, True.intro⟩, step141307⟩, True.intro⟩
  decide +kernel

theorem step80696 : Forces 13 101 10 [1,6,0,9,5,0,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80697 : Forces 13 101 10 [1,6,0,0,5,9,3,8,0,4,0,2] [] Required := by
  refine priced 5002 [(151,p 0x3262d464c4a0624e31261492934c818840c2),(43,p 0x3262d464c4a0624e31261492932c518828c2),(582,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step80698 : Forces 13 101 10 [1,6,0,0,5,0,3,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step80699 : Forces 13 101 10 [1,6,0,0,5,0,3,8,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38497 : Forces 13 101 9 [1,6,0,0,5,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step80694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80695⟩, step80696⟩, True.intro⟩, step80697⟩, True.intro⟩, True.intro⟩, step80698⟩, True.intro⟩, step80699⟩, True.intro⟩
  decide +kernel

theorem step80700 : Forces 13 101 10 [1,6,0,0,5,0,3,0,8,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141308 : Forces 13 101 11 [1,6,9,0,5,0,3,0,8,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step141309 : Forces 13 101 11 [1,6,9,10,5,0,3,0,8,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141310 : Forces 13 101 11 [1,6,9,0,5,10,3,0,8,4,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141311 : Forces 13 101 11 [1,6,9,0,5,0,3,10,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step141312 : Forces 13 101 11 [1,6,9,0,5,0,3,0,8,4,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step80701 : Forces 13 101 10 [1,6,9,0,5,0,3,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step141308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141309⟩, True.intro⟩, step141310⟩, True.intro⟩, step141311⟩, True.intro⟩, True.intro⟩, step141312⟩, True.intro⟩
  decide +kernel

theorem step80702 : Forces 13 101 10 [1,6,0,9,5,0,3,0,8,4,0,2] [] Required := by
  refine priced 10003 [(476,p 0x3262d431692a520e44731439882c518828c2),(953,p 0x3262d431692a520e447314398824418820c2)] ?_
  decide +kernel

theorem step80703 : Forces 13 101 10 [1,6,0,0,5,9,3,0,8,4,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step80704 : Forces 13 101 10 [1,6,0,0,5,0,3,9,8,4,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step80705 : Forces 13 101 10 [1,6,0,0,5,0,3,0,8,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38498 : Forces 13 101 9 [1,6,0,0,5,0,3,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step80700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80701⟩, step80702⟩, True.intro⟩, step80703⟩, True.intro⟩, step80704⟩, True.intro⟩, True.intro⟩, step80705⟩, True.intro⟩
  decide +kernel

theorem step80706 : Forces 13 101 10 [1,6,0,0,5,0,3,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80707 : Forces 13 101 10 [1,6,9,0,5,0,3,0,0,4,8,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1cc6162106),(1,p 0x2a89083873182108)] ?_
  decide +kernel

theorem step80708 : Forces 13 101 10 [1,6,0,9,5,0,3,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step80709 : Forces 13 101 10 [1,6,0,0,5,9,3,0,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step80710 : Forces 13 101 10 [1,6,0,0,5,0,3,9,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80711 : Forces 13 101 10 [1,6,0,0,5,0,3,0,9,4,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38499 : Forces 13 101 9 [1,6,0,0,5,0,3,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step80706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80707⟩, step80708⟩, True.intro⟩, step80709⟩, True.intro⟩, step80710⟩, step80711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17306 : Forces 13 101 8 [1,6,0,0,5,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38494⟩, step38495⟩, True.intro⟩, step38496⟩, True.intro⟩, step38497⟩, step38498⟩, True.intro⟩, step38499⟩, True.intro⟩
  decide +kernel

theorem step8049 : Forces 13 101 7 [1,6,0,0,5,0,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17306
  decide +kernel

theorem step17307 : Forces 13 101 8 [1,0,6,0,5,0,3,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80712 : Forces 13 101 10 [1,7,6,0,5,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80713 : Forces 13 101 10 [1,7,6,9,5,0,3,0,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step80714 : Forces 13 101 10 [1,7,6,0,5,9,3,0,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step141313 : Forces 13 101 11 [1,7,6,0,5,0,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141314 : Forces 13 101 11 [1,7,6,10,5,0,3,9,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step141315 : Forces 13 101 11 [1,7,6,0,5,10,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141316 : Forces 13 101 11 [1,7,6,0,5,0,3,9,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step141317 : Forces 13 101 11 [1,7,6,0,5,0,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80715 : Forces 13 101 10 [1,7,6,0,5,0,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141314⟩, True.intro⟩, step141315⟩, True.intro⟩, True.intro⟩, step141316⟩, True.intro⟩, step141317⟩, True.intro⟩
  decide +kernel

theorem step80716 : Forces 13 101 10 [1,7,6,0,5,0,3,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step80717 : Forces 13 101 10 [1,7,6,0,5,0,3,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step38500 : Forces 13 101 9 [1,7,6,0,5,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80713⟩, True.intro⟩, step80714⟩, True.intro⟩, step80715⟩, step80716⟩, True.intro⟩, step80717⟩, True.intro⟩
  decide +kernel

theorem step17308 : Forces 13 101 8 [1,7,6,0,5,0,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step38500
  decide +kernel

theorem step17309 : Forces 13 101 8 [1,0,6,7,5,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step17310 : Forces 13 101 8 [1,0,6,0,5,7,3,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step38501 : Forces 13 101 9 [1,0,6,0,5,0,3,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step218947 : Forces 13 101 12 [1,8,6,0,5,0,3,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218948 : Forces 13 101 12 [1,8,6,11,5,0,3,7,0,4,0,2] [] Required := by
  refine priced 10001 [(714,p 0x19316a325250292722418a),(715,p 0x19316a2a4a50252722398a),(714,p 0x18b5894a4398c),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step218949 : Forces 13 101 12 [1,8,6,0,5,11,3,7,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218950 : Forces 13 101 12 [1,8,6,0,5,0,3,7,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step218951 : Forces 13 101 12 [1,8,6,0,5,0,3,7,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step141318 : Forces 13 101 11 [1,8,6,0,5,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step218947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218948⟩, True.intro⟩, step218949⟩, True.intro⟩, True.intro⟩, step218950⟩, True.intro⟩, step218951⟩, True.intro⟩
  decide +kernel

theorem step80718 : Forces 13 101 10 [1,8,6,0,5,0,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141318
  decide +kernel

theorem step38502 : Forces 13 101 9 [1,8,6,0,5,0,3,7,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step80718
  decide +kernel

theorem step38503 : Forces 13 101 9 [1,0,6,8,5,0,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38504 : Forces 13 101 9 [1,0,6,0,5,8,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38505 : Forces 13 101 9 [1,0,6,0,5,0,3,7,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38506 : Forces 13 101 9 [1,0,6,0,5,0,3,7,0,4,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17311 : Forces 13 101 8 [1,0,6,0,5,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step38501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38502⟩, True.intro⟩, step38503⟩, True.intro⟩, step38504⟩, True.intro⟩, True.intro⟩, step38505⟩, True.intro⟩, step38506⟩, True.intro⟩
  decide +kernel

theorem step17312 : Forces 13 101 8 [1,0,6,0,5,0,3,0,7,4,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38507 : Forces 13 101 9 [1,0,6,0,5,0,3,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step38508 : Forces 13 101 9 [1,8,6,0,5,0,3,0,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38509 : Forces 13 101 9 [1,0,6,8,5,0,3,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step38510 : Forces 13 101 9 [1,0,6,0,5,8,3,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step38511 : Forces 13 101 9 [1,0,6,0,5,0,3,8,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38512 : Forces 13 101 9 [1,0,6,0,5,0,3,0,8,4,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step17313 : Forces 13 101 8 [1,0,6,0,5,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step38507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38508⟩, True.intro⟩, step38509⟩, True.intro⟩, step38510⟩, True.intro⟩, step38511⟩, step38512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8050 : Forces 13 101 7 [1,0,6,0,5,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step17307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17308⟩, True.intro⟩, step17309⟩, True.intro⟩, step17310⟩, True.intro⟩, step17311⟩, step17312⟩, True.intro⟩, step17313⟩, True.intro⟩
  decide +kernel

theorem step8051 : Forces 13 101 7 [1,0,0,6,5,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(99,p 0xc98b51964c41c99062883105962882),(891,p 0xc98b51954a41c89062873105962882),(99,p 0xc98b51954a41c88e62873105922082),(396,p 0x64c5a8aa2420e3c631438a1082),(347,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step8052 : Forces 13 101 7 [1,0,0,0,5,6,3,0,0,4,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step17314 : Forces 13 101 8 [1,0,0,0,5,0,3,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step141319 : Forces 13 101 11 [1,7,0,0,5,0,3,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218952 : Forces 13 101 12 [1,7,10,0,5,0,3,6,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218953 : Forces 13 101 12 [1,7,10,11,5,0,3,6,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218954 : Forces 13 101 12 [1,7,10,0,5,11,3,6,0,4,0,2] [] Required := by
  refine priced 10000 [(476,p 0x19316a3262502d2714930a49488e41862083102),(1429,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step218955 : Forces 13 101 12 [1,7,10,0,5,0,3,6,11,4,0,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step218956 : Forces 13 101 12 [1,7,10,0,5,0,3,6,0,4,11,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141320 : Forces 13 101 11 [1,7,10,0,5,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step218952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218953⟩, True.intro⟩, step218954⟩, True.intro⟩, True.intro⟩, step218955⟩, True.intro⟩, step218956⟩, True.intro⟩
  decide +kernel

theorem step141321 : Forces 13 101 11 [1,7,0,10,5,0,3,6,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141322 : Forces 13 101 11 [1,7,0,0,5,10,3,6,0,4,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step141323 : Forces 13 101 11 [1,7,0,0,5,0,3,6,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step218957 : Forces 13 101 12 [1,7,0,0,5,0,3,6,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383076 : Forces 13 101 14 [1,7,11,0,5,0,3,6,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383077 : Forces 13 101 14 [1,7,11,13,5,0,3,6,0,4,10,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step383078 : Forces 13 101 14 [1,7,11,0,5,13,3,6,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383079 : Forces 13 101 14 [1,7,11,0,5,0,3,6,13,4,10,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step312033 : Forces 13 101 13 [1,7,11,0,5,0,3,6,0,4,10,2] [] Required := by
  refine splitGap ?_ step383076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383077⟩, True.intro⟩, step383078⟩, True.intro⟩, True.intro⟩, step383079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218958 : Forces 13 101 12 [1,7,11,0,5,0,3,6,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step312033
  decide +kernel

theorem step218959 : Forces 13 101 12 [1,7,0,11,5,0,3,6,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step218960 : Forces 13 101 12 [1,7,0,0,5,11,3,6,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step218961 : Forces 13 101 12 [1,7,0,0,5,0,3,6,11,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141324 : Forces 13 101 11 [1,7,0,0,5,0,3,6,0,4,10,2] [] Required := by
  refine splitGap ?_ step218957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218958⟩, step218959⟩, True.intro⟩, step218960⟩, True.intro⟩, True.intro⟩, step218961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80719 : Forces 13 101 10 [1,7,0,0,5,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step141319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141320⟩, step141321⟩, True.intro⟩, step141322⟩, True.intro⟩, True.intro⟩, step141323⟩, True.intro⟩, step141324⟩, True.intro⟩
  decide +kernel

theorem step38513 : Forces 13 101 9 [1,7,0,0,5,0,3,6,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step80719
  decide +kernel

theorem step17315 : Forces 13 101 8 [1,7,0,0,5,0,3,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step38513
  decide +kernel

theorem step38514 : Forces 13 101 9 [1,0,7,0,5,0,3,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38515 : Forces 13 101 9 [1,8,7,0,5,0,3,6,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38516 : Forces 13 101 9 [1,0,7,8,5,0,3,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38517 : Forces 13 101 9 [1,0,7,0,5,8,3,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38518 : Forces 13 101 9 [1,0,7,0,5,0,3,6,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38519 : Forces 13 101 9 [1,0,7,0,5,0,3,6,0,4,8,2] [] Required := by
  refine priced 9999 [(91,p 0xc98940c49c99062911c83162882),(636,p 0xc98940c49c99062911883162882),(273,p 0x4c94a088e628b10830e1882),(182,p 0x1e318a14840a1082),(1363,p 0xa1082)] ?_
  decide +kernel

theorem step17316 : Forces 13 101 8 [1,0,7,0,5,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step38514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38515⟩, True.intro⟩, step38516⟩, True.intro⟩, step38517⟩, True.intro⟩, True.intro⟩, step38518⟩, True.intro⟩, step38519⟩, True.intro⟩
  decide +kernel

theorem step17317 : Forces 13 101 8 [1,0,0,7,5,0,3,6,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17318 : Forces 13 101 8 [1,0,0,0,5,7,3,6,0,4,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8c98940c49c624c3125268a24082),(29,p 0x64c5a8c98940c49c624c2525268a24082),(86,p 0x64c5a8c98940c49c624c25251e79e3882),(891,p 0x19316a324a5025271a4922082),(431,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17319 : Forces 13 101 8 [1,0,0,0,5,0,3,6,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step17320 : Forces 13 101 8 [1,0,0,0,5,0,3,6,0,4,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8053 : Forces 13 101 7 [1,0,0,0,5,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step17314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17315⟩, step17316⟩, step17317⟩, True.intro⟩, step17318⟩, True.intro⟩, True.intro⟩, step17319⟩, True.intro⟩, step17320⟩, True.intro⟩
  decide +kernel

theorem step8054 : Forces 13 101 7 [1,0,0,0,5,0,3,0,6,4,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step17321 : Forces 13 101 8 [1,0,0,0,5,0,3,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step17322 : Forces 13 101 8 [1,7,0,0,5,0,3,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step80720 : Forces 13 101 10 [1,0,7,0,5,0,3,0,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80721 : Forces 13 101 10 [1,9,7,0,5,0,3,0,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step80722 : Forces 13 101 10 [1,0,7,9,5,0,3,0,0,4,6,2] [] Required := by
  refine priced 10000 [(185,p 0xcb2620e44831441881cc3162882),(278,p 0xcb2620e448314398818c3162882),(185,p 0xcaa520e448314398818c3162882),(185,p 0x655250722398a1cc4162882),(834,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step80723 : Forces 13 101 10 [1,0,7,0,5,9,3,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step80724 : Forces 13 101 10 [1,0,7,0,5,0,3,9,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step80725 : Forces 13 101 10 [1,0,7,0,5,0,3,0,9,4,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38520 : Forces 13 101 9 [1,0,7,0,5,0,3,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step80720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80721⟩, True.intro⟩, step80722⟩, True.intro⟩, step80723⟩, True.intro⟩, step80724⟩, step80725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17323 : Forces 13 101 8 [1,0,7,0,5,0,3,0,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step38520
  decide +kernel

theorem step17324 : Forces 13 101 8 [1,0,0,7,5,0,3,0,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step17325 : Forces 13 101 8 [1,0,0,0,5,7,3,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step17326 : Forces 13 101 8 [1,0,0,0,5,0,3,7,0,4,6,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step17327 : Forces 13 101 8 [1,0,0,0,5,0,3,0,7,4,6,2] [] Required := by
  refine priced 9998 [(105,p 0xc94839320c51e6962882),(489,p 0xc92839320c51e5962882),(105,p 0xc92838f1cc51e5962882),(175,p 0x990838f1cc51a58e1882),(839,p 0x990838f18c51638e1882),(175,p 0x10840f18c51638a1082)] ?_
  decide +kernel

theorem step8055 : Forces 13 101 7 [1,0,0,0,5,0,3,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step17321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17322⟩, step17323⟩, step17324⟩, True.intro⟩, step17325⟩, True.intro⟩, step17326⟩, step17327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3111 : Forces 13 101 6 [1,0,0,0,5,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step8048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8049⟩, step8050⟩, step8051⟩, True.intro⟩, step8052⟩, True.intro⟩, step8053⟩, step8054⟩, True.intro⟩, step8055⟩, True.intro⟩
  decide +kernel

theorem step8056 : Forces 13 101 7 [1,0,0,0,0,5,3,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92838941889e5962882),(1,p 0x19316a32992838841879a4922082),(1,p 0xc98b5134c841c69638e1882)] ?_
  decide +kernel

theorem step80726 : Forces 13 101 10 [1,6,0,0,0,5,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step80727 : Forces 13 101 10 [1,6,9,0,0,5,3,0,0,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8caa520e25061e78a41842082102),(333,p 0x64c5a8ca64a0e21061e68841842082102),(667,p 0x19316a2a89083884187962106),(333,p 0x19316a2a89083884187922106)] ?_
  decide +kernel

theorem step141325 : Forces 13 101 11 [1,6,0,9,0,5,3,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step141326 : Forces 13 101 11 [1,6,10,9,0,5,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step141327 : Forces 13 101 11 [1,6,0,9,10,5,3,0,0,4,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d4659310714830941442083c718838c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step141328 : Forces 13 101 11 [1,6,0,9,0,5,3,10,0,4,0,2] [] Required := by
  refine priced 9999 [(833,p 0x3262d464a4a0524e252622394824418820c2),(556,p 0x3262d429291e314824318818c2),(694,p 0xc98b50a4a4314a24318818c2)] ?_
  decide +kernel

theorem step141329 : Forces 13 101 11 [1,6,0,9,0,5,3,0,10,4,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step218962 : Forces 13 101 12 [1,6,0,9,0,5,3,0,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218963 : Forces 13 101 12 [1,6,11,9,0,5,3,0,0,4,10,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e21061e3148),(1,p 0xaa2420e21061e2948),(1,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step218964 : Forces 13 101 12 [1,6,0,9,11,5,3,0,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step218965 : Forces 13 101 12 [1,6,0,9,0,5,3,11,0,4,10,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step218966 : Forces 13 101 12 [1,6,0,9,0,5,3,0,11,4,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step141330 : Forces 13 101 11 [1,6,0,9,0,5,3,0,0,4,10,2] [] Required := by
  refine splitGap ?_ step218962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218963⟩, True.intro⟩, step218964⟩, True.intro⟩, True.intro⟩, step218965⟩, step218966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80728 : Forces 13 101 10 [1,6,0,9,0,5,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step141325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141326⟩, True.intro⟩, step141327⟩, True.intro⟩, True.intro⟩, step141328⟩, step141329⟩, True.intro⟩, step141330⟩, True.intro⟩
  decide +kernel

theorem step80729 : Forces 13 101 10 [1,6,0,0,9,5,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cb2620e31061482913c718838c2),(238,p 0x3262d4655210710830f24318818c2),(238,p 0x3262d4551210710830f24318818c2),(238,p 0x3262d4551210710830d24318818c2),(596,p 0x64c5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step80730 : Forces 13 101 10 [1,6,0,0,0,5,3,9,0,4,0,2] [] Required := by
  refine priced 10003 [(67,p 0x64c5a8c98940c49c624c55144718838c2),(133,p 0x64c5a8c98940c49c624c5513c618830c2),(67,p 0x64c5a8c98940c49c624c4d13c618830c2),(233,p 0x64c5a8c98940a49c524c44f24418820c2),(1233,p 0x64c5a852523c924318818c2)] ?_
  decide +kernel

theorem step80731 : Forces 13 101 10 [1,6,0,0,0,5,3,0,9,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(1,p 0x64c5a862d254941c420c3cf24418820c2),(1,p 0x19316a22420e3c91c318818c2)] ?_
  decide +kernel

theorem step141331 : Forces 13 101 11 [1,6,0,0,0,5,3,0,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step141332 : Forces 13 101 11 [1,6,10,0,0,5,3,0,0,4,9,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step312034 : Forces 13 101 13 [1,6,0,10,0,5,3,0,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step312035 : Forces 13 101 13 [1,6,12,10,0,5,3,0,0,4,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xca6420e21061e3148),(1428,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step312036 : Forces 13 101 13 [1,6,0,10,12,5,3,0,0,4,9,2] [] Required := by
  refine priced 10001 [(1250,p 0x194c941c420c24418820c2),(417,p 0x1544841c420c24318818c2),(833,p 0x2a890838841818c6)] ?_
  decide +kernel

theorem step312037 : Forces 13 101 13 [1,6,0,10,0,5,3,12,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step312038 : Forces 13 101 13 [1,6,0,10,0,5,3,0,12,4,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step218967 : Forces 13 101 12 [1,6,0,10,0,5,3,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step312034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312035⟩, True.intro⟩, step312036⟩, True.intro⟩, True.intro⟩, step312037⟩, step312038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141333 : Forces 13 101 11 [1,6,0,10,0,5,3,0,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step218967
  decide +kernel

theorem step141334 : Forces 13 101 11 [1,6,0,0,10,5,3,0,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step141335 : Forces 13 101 11 [1,6,0,0,0,5,3,10,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step141336 : Forces 13 101 11 [1,6,0,0,0,5,3,0,10,4,9,2] [] Required := by
  refine priced 1 [(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step80732 : Forces 13 101 10 [1,6,0,0,0,5,3,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step141331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141332⟩, step141333⟩, step141334⟩, True.intro⟩, True.intro⟩, step141335⟩, step141336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38521 : Forces 13 101 9 [1,6,0,0,0,5,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80727⟩, step80728⟩, step80729⟩, True.intro⟩, True.intro⟩, step80730⟩, step80731⟩, True.intro⟩, step80732⟩, True.intro⟩
  decide +kernel

theorem step17328 : Forces 13 101 8 [1,6,0,0,0,5,3,0,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step38521
  decide +kernel

theorem step8057 : Forces 13 101 7 [1,6,0,0,0,5,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17328
  decide +kernel

theorem step8058 : Forces 13 101 7 [1,0,6,0,0,5,3,0,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step17329 : Forces 13 101 8 [1,0,0,6,0,5,3,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step17330 : Forces 13 101 8 [1,7,0,6,0,5,3,0,0,4,0,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step17331 : Forces 13 101 8 [1,0,7,6,0,5,3,0,0,4,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step17332 : Forces 13 101 8 [1,0,0,6,7,5,3,0,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step17333 : Forces 13 101 8 [1,0,0,6,0,5,3,7,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17334 : Forces 13 101 8 [1,0,0,6,0,5,3,0,7,4,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step17335 : Forces 13 101 8 [1,0,0,6,0,5,3,0,0,4,7,2] [] Required := by
  refine priced 10001 [(106,p 0x1964c41c520c4482907962882),(1171,p 0x1954941c420c3c72905922082),(106,p 0x9a2420e2c529048a1082),(213,p 0x26890838529448a1082),(744,p 0x21080a1082)] ?_
  decide +kernel

theorem step8059 : Forces 13 101 7 [1,0,0,6,0,5,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step17329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17330⟩, step17331⟩, True.intro⟩, step17332⟩, True.intro⟩, True.intro⟩, step17333⟩, step17334⟩, True.intro⟩, step17335⟩, True.intro⟩
  decide +kernel

theorem step8060 : Forces 13 101 7 [1,0,0,0,6,5,3,0,0,4,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step8061 : Forces 13 101 7 [1,0,0,0,0,5,3,6,0,4,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step8062 : Forces 13 101 7 [1,0,0,0,0,5,3,0,6,4,0,2] [] Required := by
  refine priced 10001 [(191,p 0xc98b50c5a4c98838c418aa279e3882),(319,p 0xc98b50c5a4a94838941879e4922082),(700,p 0xc98b50c5a4992838841879a4922082),(319,p 0x19316a16b48842079238e1882),(159,p 0xa1082)] ?_
  decide +kernel

theorem step8063 : Forces 13 101 7 [1,0,0,0,0,5,3,0,0,4,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step3112 : Forces 13 101 6 [1,0,0,0,0,5,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step8056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8057⟩, step8058⟩, step8059⟩, step8060⟩, True.intro⟩, True.intro⟩, step8061⟩, step8062⟩, True.intro⟩, step8063⟩, True.intro⟩
  decide +kernel

end Pure13L101
