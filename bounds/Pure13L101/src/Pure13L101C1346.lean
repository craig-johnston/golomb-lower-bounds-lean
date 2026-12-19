import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38771 : Forces 13 101 9 [1,4,7,0,6,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step38772 : Forces 13 101 9 [1,4,7,8,6,0,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step81233 : Forces 13 101 10 [1,4,7,0,6,8,0,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step81234 : Forces 13 101 10 [1,4,7,9,6,8,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step81235 : Forces 13 101 10 [1,4,7,0,6,8,9,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81236 : Forces 13 101 10 [1,4,7,0,6,8,0,3,9,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step141868 : Forces 13 101 11 [1,4,7,0,6,8,0,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step141869 : Forces 13 101 11 [1,4,7,10,6,8,0,3,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step141870 : Forces 13 101 11 [1,4,7,0,6,8,10,3,0,9,0,2] [] Required := by
  refine priced 9996 [(172,p 0x19316a326250312718930a49499041882084102),(345,p 0xc98b515292814938949868841842082102),(345,p 0x64c5a8a94940949c58841842082102),(2586,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step141871 : Forces 13 101 11 [1,4,7,0,6,8,0,3,10,9,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step141872 : Forces 13 101 11 [1,4,7,0,6,8,0,3,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81237 : Forces 13 101 10 [1,4,7,0,6,8,0,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step141868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141869⟩, True.intro⟩, True.intro⟩, step141870⟩, True.intro⟩, step141871⟩, True.intro⟩, step141872⟩, True.intro⟩
  decide +kernel

theorem step81238 : Forces 13 101 10 [1,4,7,0,6,8,0,3,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38773 : Forces 13 101 9 [1,4,7,0,6,8,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81234⟩, True.intro⟩, True.intro⟩, step81235⟩, True.intro⟩, step81236⟩, step81237⟩, step81238⟩, True.intro⟩
  decide +kernel

theorem step38774 : Forces 13 101 9 [1,4,7,0,6,0,8,3,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step38775 : Forces 13 101 9 [1,4,7,0,6,0,0,3,8,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step81239 : Forces 13 101 10 [1,4,7,0,6,0,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81240 : Forces 13 101 10 [1,4,7,9,6,0,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step141873 : Forces 13 101 11 [1,4,7,0,6,9,0,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step141874 : Forces 13 101 11 [1,4,7,10,6,9,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step141875 : Forces 13 101 11 [1,4,7,0,6,9,10,3,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8a94940949c68a41842082102),(1,p 0x19316a2a52502527162106),(1,p 0x62d6)] ?_
  decide +kernel

theorem step141876 : Forces 13 101 11 [1,4,7,0,6,9,0,3,10,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step141877 : Forces 13 101 11 [1,4,7,0,6,9,0,3,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81241 : Forces 13 101 10 [1,4,7,0,6,9,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step141873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141874⟩, True.intro⟩, True.intro⟩, step141875⟩, True.intro⟩, step141876⟩, True.intro⟩, step141877⟩, True.intro⟩
  decide +kernel

theorem step81242 : Forces 13 101 10 [1,4,7,0,6,0,9,3,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81243 : Forces 13 101 10 [1,4,7,0,6,0,0,3,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81244 : Forces 13 101 10 [1,4,7,0,6,0,0,3,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38776 : Forces 13 101 9 [1,4,7,0,6,0,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81240⟩, True.intro⟩, step81241⟩, step81242⟩, True.intro⟩, step81243⟩, True.intro⟩, step81244⟩, True.intro⟩
  decide +kernel

theorem step81245 : Forces 13 101 10 [1,4,7,0,6,0,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step81246 : Forces 13 101 10 [1,4,7,9,6,0,0,3,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step383710 : Forces 13 101 14 [1,4,7,0,6,9,0,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step383711 : Forces 13 101 14 [1,4,7,13,6,9,0,3,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step383712 : Forces 13 101 14 [1,4,7,0,6,9,13,3,0,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0x32b94940949c68a41852082902),(2500,p 0x154c94a02108)] ?_
  decide +kernel

theorem step383713 : Forces 13 101 14 [1,4,7,0,6,9,0,3,13,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0xc98a48c520992730839468c41852082902),(1667,p 0x14a50839c2108)] ?_
  decide +kernel

theorem step421833 : Forces 13 101 15 [1,4,7,0,6,9,0,3,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step421834 : Forces 13 101 15 [1,4,7,14,6,9,0,3,0,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step421835 : Forces 13 101 15 [1,4,7,0,6,9,14,3,0,13,8,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step421836 : Forces 13 101 15 [1,4,7,0,6,9,0,3,14,13,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step383714 : Forces 13 101 14 [1,4,7,0,6,9,0,3,0,13,8,2] [] Required := by
  refine splitGap ?_ step421833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421834⟩, True.intro⟩, True.intro⟩, step421835⟩, True.intro⟩, step421836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312998 : Forces 13 101 13 [1,4,7,0,6,9,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383711⟩, True.intro⟩, True.intro⟩, step383712⟩, True.intro⟩, step383713⟩, step383714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219782 : Forces 13 101 12 [1,4,7,0,6,9,0,3,0,0,8,2] [] Required := by
  refine advance 0 3 ?_ step312998
  decide +kernel

theorem step141878 : Forces 13 101 11 [1,4,7,0,6,9,0,3,0,0,8,2] [] Required := by
  refine advance 1 3 ?_ step219782
  decide +kernel

theorem step81247 : Forces 13 101 10 [1,4,7,0,6,9,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141878
  decide +kernel

theorem step81248 : Forces 13 101 10 [1,4,7,0,6,0,9,3,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81249 : Forces 13 101 10 [1,4,7,0,6,0,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81250 : Forces 13 101 10 [1,4,7,0,6,0,0,3,0,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step38777 : Forces 13 101 9 [1,4,7,0,6,0,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81246⟩, True.intro⟩, step81247⟩, step81248⟩, True.intro⟩, step81249⟩, step81250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17419 : Forces 13 101 8 [1,4,7,0,6,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38772⟩, True.intro⟩, step38773⟩, step38774⟩, True.intro⟩, step38775⟩, step38776⟩, step38777⟩, True.intro⟩
  decide +kernel

theorem step38778 : Forces 13 101 9 [1,4,0,7,6,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step38779 : Forces 13 101 9 [1,4,8,7,6,0,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step38780 : Forces 13 101 9 [1,4,0,7,6,8,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step38781 : Forces 13 101 9 [1,4,0,7,6,0,8,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step38782 : Forces 13 101 9 [1,4,0,7,6,0,0,3,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step38783 : Forces 13 101 9 [1,4,0,7,6,0,0,3,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step81251 : Forces 13 101 10 [1,4,0,7,6,0,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81252 : Forces 13 101 10 [1,4,9,7,6,0,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step81253 : Forces 13 101 10 [1,4,0,7,6,9,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step219783 : Forces 13 101 12 [1,4,0,7,6,0,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219784 : Forces 13 101 12 [1,4,11,7,6,0,9,3,0,0,8,2] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step219785 : Forces 13 101 12 [1,4,0,7,6,11,9,3,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step219786 : Forces 13 101 12 [1,4,0,7,6,0,9,3,11,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step421837 : Forces 13 101 15 [1,4,0,7,6,0,9,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421838 : Forces 13 101 15 [1,4,14,7,6,0,9,3,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step440069 : Forces 13 101 16 [1,4,0,7,6,14,9,3,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440070 : Forces 13 101 16 [1,4,15,7,6,14,9,3,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step440071 : Forces 13 101 16 [1,4,0,7,6,14,9,3,15,11,8,2] [] Required := by
  refine collision 3 7 8 12 36 ?_
  decide +kernel

theorem step421839 : Forces 13 101 15 [1,4,0,7,6,14,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step440069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421840 : Forces 13 101 15 [1,4,0,7,6,0,9,3,14,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step383715 : Forces 13 101 14 [1,4,0,7,6,0,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step421837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421838⟩, True.intro⟩, True.intro⟩, step421839⟩, True.intro⟩, True.intro⟩, step421840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312999 : Forces 13 101 13 [1,4,0,7,6,0,9,3,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step383715
  decide +kernel

theorem step219787 : Forces 13 101 12 [1,4,0,7,6,0,9,3,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step312999
  decide +kernel

theorem step141879 : Forces 13 101 11 [1,4,0,7,6,0,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step219783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219784⟩, True.intro⟩, True.intro⟩, step219785⟩, True.intro⟩, True.intro⟩, step219786⟩, step219787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81254 : Forces 13 101 10 [1,4,0,7,6,0,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141879
  decide +kernel

theorem step81255 : Forces 13 101 10 [1,4,0,7,6,0,0,3,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step219788 : Forces 13 101 12 [1,4,0,7,6,0,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step219789 : Forces 13 101 12 [1,4,11,7,6,0,0,3,0,9,8,2] [] Required := by
  refine priced 9999 [(588,p 0xc9894154483143988),(588,p 0xb9494114473143188),(589,p 0xa4a489e318a)] ?_
  decide +kernel

theorem step219790 : Forces 13 101 12 [1,4,0,7,6,11,0,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step313000 : Forces 13 101 13 [1,4,0,7,6,0,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313001 : Forces 13 101 13 [1,4,12,7,6,0,11,3,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step440072 : Forces 13 101 16 [1,4,0,7,6,12,11,3,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440073 : Forces 13 101 16 [1,4,15,7,6,12,11,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step440074 : Forces 13 101 16 [1,4,0,7,6,12,11,3,15,9,8,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step421841 : Forces 13 101 15 [1,4,0,7,6,12,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step440072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383716 : Forces 13 101 14 [1,4,0,7,6,12,11,3,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step421841
  decide +kernel

theorem step313002 : Forces 13 101 13 [1,4,0,7,6,12,11,3,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step383716
  decide +kernel

theorem step313003 : Forces 13 101 13 [1,4,0,7,6,0,11,3,12,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step219791 : Forces 13 101 12 [1,4,0,7,6,0,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step313000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313001⟩, True.intro⟩, True.intro⟩, step313002⟩, True.intro⟩, True.intro⟩, step313003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219792 : Forces 13 101 12 [1,4,0,7,6,0,0,3,11,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2)] ?_
  decide +kernel

theorem step141880 : Forces 13 101 11 [1,4,0,7,6,0,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step219788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219789⟩, True.intro⟩, True.intro⟩, step219790⟩, step219791⟩, True.intro⟩, step219792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81256 : Forces 13 101 10 [1,4,0,7,6,0,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141880
  decide +kernel

theorem step38784 : Forces 13 101 9 [1,4,0,7,6,0,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81252⟩, True.intro⟩, True.intro⟩, step81253⟩, step81254⟩, True.intro⟩, step81255⟩, step81256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17420 : Forces 13 101 8 [1,4,0,7,6,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38779⟩, True.intro⟩, True.intro⟩, step38780⟩, step38781⟩, True.intro⟩, step38782⟩, step38783⟩, step38784⟩, True.intro⟩
  decide +kernel

theorem step38785 : Forces 13 101 9 [1,4,0,0,6,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step38786 : Forces 13 101 9 [1,4,8,0,6,7,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step38787 : Forces 13 101 9 [1,4,0,8,6,7,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step38788 : Forces 13 101 9 [1,4,0,0,6,7,8,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step38789 : Forces 13 101 9 [1,4,0,0,6,7,0,3,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step81257 : Forces 13 101 10 [1,4,0,0,6,7,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81258 : Forces 13 101 10 [1,4,9,0,6,7,0,3,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step81259 : Forces 13 101 10 [1,4,0,9,6,7,0,3,0,8,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81260 : Forces 13 101 10 [1,4,0,0,6,7,9,3,0,8,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544818840c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step81261 : Forces 13 101 10 [1,4,0,0,6,7,0,3,9,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step141881 : Forces 13 101 11 [1,4,0,0,6,7,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step313004 : Forces 13 101 13 [1,4,10,0,6,7,0,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step313005 : Forces 13 101 13 [1,4,10,12,6,7,0,3,0,8,9,2] [] Required := by
  refine priced 10000 [(411,p 0x32625054939841ca),(222,p 0x3262504c939841ca),(126,p 0x325a504c839841ca),(159,p 0x2e52504c839841ca),(601,p 0x1325282241cc),(32,p 0x4c94a041ce),(31,p 0x94a441ce)] ?_
  decide +kernel

theorem step313006 : Forces 13 101 13 [1,4,10,0,6,7,12,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313007 : Forces 13 101 13 [1,4,10,0,6,7,0,3,12,8,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step219793 : Forces 13 101 12 [1,4,10,0,6,7,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step313004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313005⟩, True.intro⟩, True.intro⟩, step313006⟩, True.intro⟩, step313007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141882 : Forces 13 101 11 [1,4,10,0,6,7,0,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step219793
  decide +kernel

theorem step141883 : Forces 13 101 11 [1,4,0,10,6,7,0,3,0,8,9,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step141884 : Forces 13 101 11 [1,4,0,0,6,7,10,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step141885 : Forces 13 101 11 [1,4,0,0,6,7,0,3,10,8,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step81262 : Forces 13 101 10 [1,4,0,0,6,7,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step141881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141882⟩, step141883⟩, True.intro⟩, True.intro⟩, step141884⟩, True.intro⟩, step141885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38790 : Forces 13 101 9 [1,4,0,0,6,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81258⟩, step81259⟩, True.intro⟩, True.intro⟩, step81260⟩, True.intro⟩, step81261⟩, True.intro⟩, step81262⟩, True.intro⟩
  decide +kernel

theorem step81263 : Forces 13 101 10 [1,4,0,0,6,7,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81264 : Forces 13 101 10 [1,4,9,0,6,7,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step81265 : Forces 13 101 10 [1,4,0,9,6,7,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step81266 : Forces 13 101 10 [1,4,0,0,6,7,9,3,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938d1c318818c2)] ?_
  decide +kernel

theorem step219794 : Forces 13 101 12 [1,4,0,0,6,7,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step421842 : Forces 13 101 15 [1,4,11,0,6,7,0,3,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step421843 : Forces 13 101 15 [1,4,11,14,6,7,0,3,9,0,8,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step421844 : Forces 13 101 15 [1,4,11,0,6,7,14,3,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step450059 : Forces 13 101 18 [1,4,11,0,6,7,0,3,9,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450060 : Forces 13 101 18 [1,4,11,17,6,7,0,3,9,14,8,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step450061 : Forces 13 101 18 [1,4,11,0,6,7,17,3,9,14,8,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step447566 : Forces 13 101 17 [1,4,11,0,6,7,0,3,9,14,8,2] [] Required := by
  refine splitGap ?_ step450059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450060⟩, True.intro⟩, True.intro⟩, step450061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440075 : Forces 13 101 16 [1,4,11,0,6,7,0,3,9,14,8,2] [] Required := by
  refine advance 0 3 ?_ step447566
  decide +kernel

theorem step421845 : Forces 13 101 15 [1,4,11,0,6,7,0,3,9,14,8,2] [] Required := by
  refine advance 1 3 ?_ step440075
  decide +kernel

theorem step383717 : Forces 13 101 14 [1,4,11,0,6,7,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step421842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421843⟩, True.intro⟩, True.intro⟩, step421844⟩, True.intro⟩, True.intro⟩, step421845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313008 : Forces 13 101 13 [1,4,11,0,6,7,0,3,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step383717
  decide +kernel

theorem step219795 : Forces 13 101 12 [1,4,11,0,6,7,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step313008
  decide +kernel

theorem step219796 : Forces 13 101 12 [1,4,0,11,6,7,0,3,9,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step219797 : Forces 13 101 12 [1,4,0,0,6,7,11,3,9,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e314614a2933c618830c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step421846 : Forces 13 101 15 [1,4,0,0,6,7,0,3,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step421847 : Forces 13 101 15 [1,4,14,0,6,7,0,3,9,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421848 : Forces 13 101 15 [1,4,0,14,6,7,0,3,9,11,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step421849 : Forces 13 101 15 [1,4,0,0,6,7,14,3,9,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step383718 : Forces 13 101 14 [1,4,0,0,6,7,0,3,9,11,8,2] [] Required := by
  refine splitGap ?_ step421846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421847⟩, step421848⟩, True.intro⟩, True.intro⟩, step421849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313009 : Forces 13 101 13 [1,4,0,0,6,7,0,3,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step383718
  decide +kernel

theorem step219798 : Forces 13 101 12 [1,4,0,0,6,7,0,3,9,11,8,2] [] Required := by
  refine advance 7 9 ?_ step313009
  decide +kernel

theorem step141886 : Forces 13 101 11 [1,4,0,0,6,7,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step219794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219795⟩, step219796⟩, True.intro⟩, True.intro⟩, step219797⟩, True.intro⟩, True.intro⟩, step219798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81267 : Forces 13 101 10 [1,4,0,0,6,7,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141886
  decide +kernel

theorem step219799 : Forces 13 101 12 [1,4,0,0,6,7,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step313010 : Forces 13 101 13 [1,4,11,0,6,7,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step313011 : Forces 13 101 13 [1,4,11,12,6,7,0,3,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839441c8)] ?_
  decide +kernel

theorem step313012 : Forces 13 101 13 [1,4,11,0,6,7,12,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313013 : Forces 13 101 13 [1,4,11,0,6,7,0,3,12,9,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step219800 : Forces 13 101 12 [1,4,11,0,6,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step313010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313011⟩, True.intro⟩, True.intro⟩, step313012⟩, True.intro⟩, step313013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219801 : Forces 13 101 12 [1,4,0,11,6,7,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step313014 : Forces 13 101 13 [1,4,0,0,6,7,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313015 : Forces 13 101 13 [1,4,12,0,6,7,11,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313016 : Forces 13 101 13 [1,4,0,12,6,7,11,3,0,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step313017 : Forces 13 101 13 [1,4,0,0,6,7,11,3,12,9,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step219802 : Forces 13 101 12 [1,4,0,0,6,7,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step313014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313015⟩, step313016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313018 : Forces 13 101 13 [1,4,0,0,6,7,0,3,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step313019 : Forces 13 101 13 [1,4,12,0,6,7,0,3,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step440076 : Forces 13 101 16 [1,4,0,12,6,7,0,3,11,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step440077 : Forces 13 101 16 [1,4,15,12,6,7,0,3,11,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step440078 : Forces 13 101 16 [1,4,0,12,6,7,15,3,11,9,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step421850 : Forces 13 101 15 [1,4,0,12,6,7,0,3,11,9,8,2] [] Required := by
  refine splitGap ?_ step440076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383719 : Forces 13 101 14 [1,4,0,12,6,7,0,3,11,9,8,2] [] Required := by
  refine advance 7 9 ?_ step421850
  decide +kernel

theorem step313020 : Forces 13 101 13 [1,4,0,12,6,7,0,3,11,9,8,2] [] Required := by
  refine advance 4 6 ?_ step383719
  decide +kernel

theorem step313021 : Forces 13 101 13 [1,4,0,0,6,7,12,3,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step219803 : Forces 13 101 12 [1,4,0,0,6,7,0,3,11,9,8,2] [] Required := by
  refine splitGap ?_ step313018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313019⟩, step313020⟩, True.intro⟩, True.intro⟩, step313021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141887 : Forces 13 101 11 [1,4,0,0,6,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step219799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219800⟩, step219801⟩, True.intro⟩, True.intro⟩, step219802⟩, True.intro⟩, step219803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81268 : Forces 13 101 10 [1,4,0,0,6,7,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141887
  decide +kernel

theorem step38791 : Forces 13 101 9 [1,4,0,0,6,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81264⟩, step81265⟩, True.intro⟩, True.intro⟩, step81266⟩, True.intro⟩, step81267⟩, step81268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17421 : Forces 13 101 8 [1,4,0,0,6,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38786⟩, step38787⟩, True.intro⟩, True.intro⟩, step38788⟩, True.intro⟩, step38789⟩, step38790⟩, step38791⟩, True.intro⟩
  decide +kernel

theorem step38792 : Forces 13 101 9 [1,4,0,0,6,0,7,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step81269 : Forces 13 101 10 [1,4,8,0,6,0,7,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step81270 : Forces 13 101 10 [1,4,8,9,6,0,7,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step81271 : Forces 13 101 10 [1,4,8,0,6,9,7,3,0,0,0,2] [] Required := by
  refine priced 16 [(2,p 0xcb2a94940949c58a41842082102),(1,p 0x6594c94a02908),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step81272 : Forces 13 101 10 [1,4,8,0,6,0,7,3,9,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step219804 : Forces 13 101 12 [1,4,8,0,6,0,7,3,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step219805 : Forces 13 101 12 [1,4,8,11,6,0,7,3,0,9,0,2] [] Required := by
  refine priced 10001 [(714,p 0x19316a325250292722418a),(715,p 0x19316a2a4a50252722398a),(714,p 0x18b5894a4398c),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step219806 : Forces 13 101 12 [1,4,8,0,6,11,7,3,0,9,0,2] [] Required := by
  refine priced 9998 [(441,p 0x19316a326250312714930a49489041882084102),(588,p 0x64c5a8a94940949c2908),(3236,p 0x5ad6)] ?_
  decide +kernel

theorem step219807 : Forces 13 101 12 [1,4,8,0,6,0,7,3,11,9,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a862d244831458a41852082902),(715,p 0x3262d444731458a41842082102),(714,p 0xc5ac398c),(714,p 0xc5ac318c)] ?_
  decide +kernel

theorem step219808 : Forces 13 101 12 [1,4,8,0,6,0,7,3,0,9,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step141888 : Forces 13 101 11 [1,4,8,0,6,0,7,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step219804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219805⟩, True.intro⟩, step219806⟩, True.intro⟩, True.intro⟩, step219807⟩, True.intro⟩, step219808⟩, True.intro⟩
  decide +kernel

theorem step81273 : Forces 13 101 10 [1,4,8,0,6,0,7,3,0,9,0,2] [] Required := by
  refine advance 6 8 ?_ step141888
  decide +kernel

theorem step81274 : Forces 13 101 10 [1,4,8,0,6,0,7,3,0,0,9,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step38793 : Forces 13 101 9 [1,4,8,0,6,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81270⟩, True.intro⟩, step81271⟩, True.intro⟩, True.intro⟩, step81272⟩, step81273⟩, step81274⟩, True.intro⟩
  decide +kernel

theorem step38794 : Forces 13 101 9 [1,4,0,8,6,0,7,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step38795 : Forces 13 101 9 [1,4,0,0,6,8,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step38796 : Forces 13 101 9 [1,4,0,0,6,0,7,3,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step81275 : Forces 13 101 10 [1,4,0,0,6,0,7,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step219809 : Forces 13 101 12 [1,4,9,0,6,0,7,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step219810 : Forces 13 101 12 [1,4,9,11,6,0,7,3,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step219811 : Forces 13 101 12 [1,4,9,0,6,11,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(1250,p 0x64c5a8a94940949c58a41842082102),(417,p 0x64c5a8a94940949c2908),(833,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step219812 : Forces 13 101 12 [1,4,9,0,6,0,7,3,11,8,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step219813 : Forces 13 101 12 [1,4,9,0,6,0,7,3,0,8,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step141889 : Forces 13 101 11 [1,4,9,0,6,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step219809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219810⟩, True.intro⟩, step219811⟩, True.intro⟩, True.intro⟩, step219812⟩, True.intro⟩, step219813⟩, True.intro⟩
  decide +kernel

theorem step81276 : Forces 13 101 10 [1,4,9,0,6,0,7,3,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step141889
  decide +kernel

theorem step81277 : Forces 13 101 10 [1,4,0,9,6,0,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step81278 : Forces 13 101 10 [1,4,0,0,6,9,7,3,0,8,0,2] [] Required := by
  refine priced 10007 [(267,p 0x3262d464c4a0624e312616929544818840c2),(400,p 0xc98b515292812938d24318818c2),(1200,p 0x64c5a8992940b1c318818c2),(133,p 0xb5ac2108)] ?_
  decide +kernel

theorem step81279 : Forces 13 101 10 [1,4,0,0,6,0,7,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step313022 : Forces 13 101 13 [1,4,0,0,6,0,7,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313023 : Forces 13 101 13 [1,4,12,0,6,0,7,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step383720 : Forces 13 101 14 [1,4,0,12,6,0,7,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383721 : Forces 13 101 14 [1,4,13,12,6,0,7,3,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step383722 : Forces 13 101 14 [1,4,0,12,6,13,7,3,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step383723 : Forces 13 101 14 [1,4,0,12,6,0,7,3,13,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step313024 : Forces 13 101 13 [1,4,0,12,6,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step383720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383721⟩, True.intro⟩, True.intro⟩, step383722⟩, True.intro⟩, True.intro⟩, step383723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313025 : Forces 13 101 13 [1,4,0,0,6,12,7,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313026 : Forces 13 101 13 [1,4,0,0,6,0,7,3,12,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step219814 : Forces 13 101 12 [1,4,0,0,6,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step313022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313023⟩, step313024⟩, True.intro⟩, step313025⟩, True.intro⟩, True.intro⟩, step313026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141890 : Forces 13 101 11 [1,4,0,0,6,0,7,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step219814
  decide +kernel

theorem step81280 : Forces 13 101 10 [1,4,0,0,6,0,7,3,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step141890
  decide +kernel

theorem step38797 : Forces 13 101 9 [1,4,0,0,6,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81276⟩, step81277⟩, True.intro⟩, step81278⟩, True.intro⟩, True.intro⟩, step81279⟩, True.intro⟩, step81280⟩, True.intro⟩
  decide +kernel

theorem step38798 : Forces 13 101 9 [1,4,0,0,6,0,7,3,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17422 : Forces 13 101 8 [1,4,0,0,6,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38793⟩, step38794⟩, True.intro⟩, step38795⟩, True.intro⟩, True.intro⟩, step38796⟩, step38797⟩, step38798⟩, True.intro⟩
  decide +kernel

end Pure13L101
