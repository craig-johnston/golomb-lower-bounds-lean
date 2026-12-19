import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77245 : Forces 13 101 10 [1,7,0,0,3,0,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step137401 : Forces 13 101 11 [1,7,9,0,3,0,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step137402 : Forces 13 101 11 [1,7,9,10,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 9998 [(435,p 0x6592d282689062873103186),(435,p 0x32c9694134483143188),(434,p 0x32c9494134483143188)] ?_
  decide +kernel

theorem step214054 : Forces 13 101 12 [1,7,9,0,3,10,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step214055 : Forces 13 101 12 [1,7,9,11,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step214056 : Forces 13 101 12 [1,7,9,0,3,10,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step214057 : Forces 13 101 12 [1,7,9,0,3,10,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step214058 : Forces 13 101 12 [1,7,9,0,3,10,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137403 : Forces 13 101 11 [1,7,9,0,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214055⟩, True.intro⟩, True.intro⟩, step214056⟩, True.intro⟩, step214057⟩, step214058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214059 : Forces 13 101 12 [1,7,9,0,3,0,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step306608 : Forces 13 101 13 [1,7,9,11,3,0,10,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step306609 : Forces 13 101 13 [1,7,9,11,3,12,10,5,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306610 : Forces 13 101 13 [1,7,9,11,3,0,10,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306611 : Forces 13 101 13 [1,7,9,11,3,0,10,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214060 : Forces 13 101 12 [1,7,9,11,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306609⟩, True.intro⟩, True.intro⟩, step306610⟩, step306611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306612 : Forces 13 101 13 [1,7,9,0,3,11,10,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step306613 : Forces 13 101 13 [1,7,9,12,3,11,10,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306614 : Forces 13 101 13 [1,7,9,0,3,11,10,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306615 : Forces 13 101 13 [1,7,9,0,3,11,10,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214061 : Forces 13 101 12 [1,7,9,0,3,11,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306614⟩, step306615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214062 : Forces 13 101 12 [1,7,9,0,3,0,10,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step214063 : Forces 13 101 12 [1,7,9,0,3,0,10,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137404 : Forces 13 101 11 [1,7,9,0,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214060⟩, True.intro⟩, step214061⟩, True.intro⟩, True.intro⟩, step214062⟩, step214063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214064 : Forces 13 101 12 [1,7,9,0,3,0,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step214065 : Forces 13 101 12 [1,7,9,11,3,0,0,5,10,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482689062863103186)] ?_
  decide +kernel

theorem step306616 : Forces 13 101 13 [1,7,9,0,3,11,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step306617 : Forces 13 101 13 [1,7,9,12,3,11,0,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step306618 : Forces 13 101 13 [1,7,9,0,3,11,12,5,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step306619 : Forces 13 101 13 [1,7,9,0,3,11,0,5,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214066 : Forces 13 101 12 [1,7,9,0,3,11,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step306616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306617⟩, True.intro⟩, True.intro⟩, step306618⟩, True.intro⟩, True.intro⟩, step306619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214067 : Forces 13 101 12 [1,7,9,0,3,0,11,5,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step214068 : Forces 13 101 12 [1,7,9,0,3,0,0,5,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137405 : Forces 13 101 11 [1,7,9,0,3,0,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step214064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214065⟩, True.intro⟩, step214066⟩, step214067⟩, True.intro⟩, True.intro⟩, step214068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137406 : Forces 13 101 11 [1,7,9,0,3,0,0,5,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step77246 : Forces 13 101 10 [1,7,9,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step137401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137402⟩, True.intro⟩, step137403⟩, step137404⟩, True.intro⟩, step137405⟩, step137406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137407 : Forces 13 101 11 [1,7,0,9,3,0,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step137408 : Forces 13 101 11 [1,7,10,9,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 9998 [(435,p 0x6592d282689062873103186),(435,p 0x32c9694134483143188),(434,p 0x32c9494134483143188)] ?_
  decide +kernel

theorem step214069 : Forces 13 101 12 [1,7,0,9,3,10,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step214070 : Forces 13 101 12 [1,7,11,9,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step214071 : Forces 13 101 12 [1,7,0,9,3,10,11,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step214072 : Forces 13 101 12 [1,7,0,9,3,10,0,5,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step419582 : Forces 13 101 15 [1,7,0,9,3,10,0,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step419583 : Forces 13 101 15 [1,7,14,9,3,10,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step447001 : Forces 13 101 17 [1,7,0,9,3,10,14,5,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447002 : Forces 13 101 17 [1,7,16,9,3,10,14,5,0,11,4,2] [] Required := by
  refine collision 0 3 5 7 24 ?_
  decide +kernel

theorem step447003 : Forces 13 101 17 [1,7,0,9,3,10,14,5,16,11,4,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step439098 : Forces 13 101 16 [1,7,0,9,3,10,14,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step447001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419584 : Forces 13 101 15 [1,7,0,9,3,10,14,5,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439098
  decide +kernel

theorem step447004 : Forces 13 101 17 [1,7,0,9,3,10,0,5,14,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447005 : Forces 13 101 17 [1,7,16,9,3,10,0,5,14,11,4,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step447006 : Forces 13 101 17 [1,7,0,9,3,10,16,5,14,11,4,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step439099 : Forces 13 101 16 [1,7,0,9,3,10,0,5,14,11,4,2] [] Required := by
  refine splitGap ?_ step447004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419585 : Forces 13 101 15 [1,7,0,9,3,10,0,5,14,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439099
  decide +kernel

theorem step379243 : Forces 13 101 14 [1,7,0,9,3,10,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step419582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419584⟩, True.intro⟩, step419585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306620 : Forces 13 101 13 [1,7,0,9,3,10,0,5,0,11,4,2] [] Required := by
  refine advance 4 6 ?_ step379243
  decide +kernel

theorem step214073 : Forces 13 101 12 [1,7,0,9,3,10,0,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step306620
  decide +kernel

theorem step137409 : Forces 13 101 11 [1,7,0,9,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214071⟩, True.intro⟩, step214072⟩, step214073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214074 : Forces 13 101 12 [1,7,0,9,3,0,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step214075 : Forces 13 101 12 [1,7,11,9,3,0,10,5,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32c98940949c89062873103186)] ?_
  decide +kernel

theorem step379244 : Forces 13 101 14 [1,7,0,9,3,11,10,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step379245 : Forces 13 101 14 [1,7,13,9,3,11,10,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step379246 : Forces 13 101 14 [1,7,0,9,3,11,10,5,13,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step447007 : Forces 13 101 17 [1,7,0,9,3,11,10,5,0,13,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447008 : Forces 13 101 17 [1,7,16,9,3,11,10,5,0,13,4,2] [] Required := by
  refine collision 0 3 4 7 24 ?_
  decide +kernel

theorem step447009 : Forces 13 101 17 [1,7,0,9,3,11,10,5,16,13,4,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step439100 : Forces 13 101 16 [1,7,0,9,3,11,10,5,0,13,4,2] [] Required := by
  refine splitGap ?_ step447007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419586 : Forces 13 101 15 [1,7,0,9,3,11,10,5,0,13,4,2] [] Required := by
  refine advance 6 8 ?_ step439100
  decide +kernel

theorem step379247 : Forces 13 101 14 [1,7,0,9,3,11,10,5,0,13,4,2] [] Required := by
  refine advance 4 6 ?_ step419586
  decide +kernel

theorem step306621 : Forces 13 101 13 [1,7,0,9,3,11,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step379244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379246⟩, step379247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214076 : Forces 13 101 12 [1,7,0,9,3,11,10,5,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306621
  decide +kernel

theorem step379248 : Forces 13 101 14 [1,7,0,9,3,0,10,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step419587 : Forces 13 101 15 [1,7,13,9,3,0,10,5,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step419588 : Forces 13 101 15 [1,7,13,9,3,14,10,5,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step419589 : Forces 13 101 15 [1,7,13,9,3,0,10,5,11,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step379249 : Forces 13 101 14 [1,7,13,9,3,0,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step419587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379250 : Forces 13 101 14 [1,7,0,9,3,13,10,5,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step379251 : Forces 13 101 14 [1,7,0,9,3,0,10,5,11,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step306622 : Forces 13 101 13 [1,7,0,9,3,0,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step379248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379249⟩, True.intro⟩, True.intro⟩, step379250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214077 : Forces 13 101 12 [1,7,0,9,3,0,10,5,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306622
  decide +kernel

theorem step214078 : Forces 13 101 12 [1,7,0,9,3,0,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step137410 : Forces 13 101 11 [1,7,0,9,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214075⟩, True.intro⟩, True.intro⟩, step214076⟩, True.intro⟩, True.intro⟩, step214077⟩, step214078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214079 : Forces 13 101 12 [1,7,0,9,3,0,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step214080 : Forces 13 101 12 [1,7,11,9,3,0,0,5,10,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482689062863103186)] ?_
  decide +kernel

theorem step214081 : Forces 13 101 12 [1,7,0,9,3,11,0,5,10,0,4,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730939441c834518828c2),(1,p 0xc98a48c520990730839439c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step379252 : Forces 13 101 14 [1,7,0,9,3,0,11,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step419590 : Forces 13 101 15 [1,7,13,9,3,0,11,5,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step419591 : Forces 13 101 15 [1,7,13,9,3,14,11,5,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step419592 : Forces 13 101 15 [1,7,13,9,3,0,11,5,10,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step379253 : Forces 13 101 14 [1,7,13,9,3,0,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step419590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379254 : Forces 13 101 14 [1,7,0,9,3,13,11,5,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step379255 : Forces 13 101 14 [1,7,0,9,3,0,11,5,10,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step306623 : Forces 13 101 13 [1,7,0,9,3,0,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step379252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379253⟩, True.intro⟩, True.intro⟩, step379254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214082 : Forces 13 101 12 [1,7,0,9,3,0,11,5,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306623
  decide +kernel

theorem step214083 : Forces 13 101 12 [1,7,0,9,3,0,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step137411 : Forces 13 101 11 [1,7,0,9,3,0,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step214079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214080⟩, True.intro⟩, True.intro⟩, step214081⟩, step214082⟩, True.intro⟩, True.intro⟩, step214083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214084 : Forces 13 101 12 [1,7,0,9,3,0,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step214085 : Forces 13 101 12 [1,7,11,9,3,0,0,5,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step214086 : Forces 13 101 12 [1,7,0,9,3,11,0,5,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step214087 : Forces 13 101 12 [1,7,0,9,3,0,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step214088 : Forces 13 101 12 [1,7,0,9,3,0,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step137412 : Forces 13 101 11 [1,7,0,9,3,0,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step214084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214085⟩, True.intro⟩, True.intro⟩, step214086⟩, step214087⟩, True.intro⟩, step214088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77247 : Forces 13 101 10 [1,7,0,9,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step137407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137408⟩, True.intro⟩, True.intro⟩, step137409⟩, step137410⟩, True.intro⟩, step137411⟩, step137412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137413 : Forces 13 101 11 [1,7,0,0,3,9,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214089 : Forces 13 101 12 [1,7,10,0,3,9,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step214090 : Forces 13 101 12 [1,7,10,11,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step379256 : Forces 13 101 14 [1,7,10,0,3,9,11,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step379257 : Forces 13 101 14 [1,7,10,13,3,9,11,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step379258 : Forces 13 101 14 [1,7,10,0,3,9,11,5,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379259 : Forces 13 101 14 [1,7,10,0,3,9,11,5,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306624 : Forces 13 101 13 [1,7,10,0,3,9,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step379256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379258⟩, step379259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214091 : Forces 13 101 12 [1,7,10,0,3,9,11,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306624
  decide +kernel

theorem step379260 : Forces 13 101 14 [1,7,10,0,3,9,0,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379261 : Forces 13 101 14 [1,7,10,13,3,9,0,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379262 : Forces 13 101 14 [1,7,10,0,3,9,13,5,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step379263 : Forces 13 101 14 [1,7,10,0,3,9,0,5,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306625 : Forces 13 101 13 [1,7,10,0,3,9,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step379260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379261⟩, True.intro⟩, True.intro⟩, step379262⟩, True.intro⟩, True.intro⟩, step379263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214092 : Forces 13 101 12 [1,7,10,0,3,9,0,5,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306625
  decide +kernel

theorem step214093 : Forces 13 101 12 [1,7,10,0,3,9,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137414 : Forces 13 101 11 [1,7,10,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214090⟩, True.intro⟩, True.intro⟩, step214091⟩, True.intro⟩, step214092⟩, step214093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214094 : Forces 13 101 12 [1,7,0,10,3,9,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step214095 : Forces 13 101 12 [1,7,11,10,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step214096 : Forces 13 101 12 [1,7,0,10,3,9,11,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step214097 : Forces 13 101 12 [1,7,0,10,3,9,0,5,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step419593 : Forces 13 101 15 [1,7,0,10,3,9,0,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step419594 : Forces 13 101 15 [1,7,14,10,3,9,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step447010 : Forces 13 101 17 [1,7,0,10,3,9,14,5,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447011 : Forces 13 101 17 [1,7,16,10,3,9,14,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 23 ?_
  decide +kernel

theorem step447012 : Forces 13 101 17 [1,7,0,10,3,9,14,5,16,11,4,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step439101 : Forces 13 101 16 [1,7,0,10,3,9,14,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step447010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419595 : Forces 13 101 15 [1,7,0,10,3,9,14,5,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439101
  decide +kernel

theorem step447013 : Forces 13 101 17 [1,7,0,10,3,9,0,5,14,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447014 : Forces 13 101 17 [1,7,16,10,3,9,0,5,14,11,4,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step447015 : Forces 13 101 17 [1,7,0,10,3,9,16,5,14,11,4,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step439102 : Forces 13 101 16 [1,7,0,10,3,9,0,5,14,11,4,2] [] Required := by
  refine splitGap ?_ step447013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419596 : Forces 13 101 15 [1,7,0,10,3,9,0,5,14,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439102
  decide +kernel

theorem step379264 : Forces 13 101 14 [1,7,0,10,3,9,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step419593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419595⟩, True.intro⟩, step419596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306626 : Forces 13 101 13 [1,7,0,10,3,9,0,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step379264
  decide +kernel

theorem step214098 : Forces 13 101 12 [1,7,0,10,3,9,0,5,0,11,4,2] [] Required := by
  refine advance 4 6 ?_ step306626
  decide +kernel

theorem step137415 : Forces 13 101 11 [1,7,0,10,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214096⟩, True.intro⟩, step214097⟩, step214098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214099 : Forces 13 101 12 [1,7,0,0,3,9,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step214100 : Forces 13 101 12 [1,7,11,0,3,9,10,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step379265 : Forces 13 101 14 [1,7,0,11,3,9,10,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step379266 : Forces 13 101 14 [1,7,13,11,3,9,10,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step379267 : Forces 13 101 14 [1,7,0,11,3,9,10,5,13,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step379268 : Forces 13 101 14 [1,7,0,11,3,9,10,5,0,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306627 : Forces 13 101 13 [1,7,0,11,3,9,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step379265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379267⟩, step379268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214101 : Forces 13 101 12 [1,7,0,11,3,9,10,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306627
  decide +kernel

theorem step379269 : Forces 13 101 14 [1,7,0,0,3,9,10,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419597 : Forces 13 101 15 [1,7,13,0,3,9,10,5,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419598 : Forces 13 101 15 [1,7,13,14,3,9,10,5,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step419599 : Forces 13 101 15 [1,7,13,0,3,9,10,5,11,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step379270 : Forces 13 101 14 [1,7,13,0,3,9,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step419597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379271 : Forces 13 101 14 [1,7,0,13,3,9,10,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379272 : Forces 13 101 14 [1,7,0,0,3,9,10,5,11,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306628 : Forces 13 101 13 [1,7,0,0,3,9,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step379269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379270⟩, step379271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214102 : Forces 13 101 12 [1,7,0,0,3,9,10,5,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306628
  decide +kernel

theorem step214103 : Forces 13 101 12 [1,7,0,0,3,9,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step137416 : Forces 13 101 11 [1,7,0,0,3,9,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214100⟩, step214101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214102⟩, step214103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214104 : Forces 13 101 12 [1,7,0,0,3,9,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379273 : Forces 13 101 14 [1,7,11,0,3,9,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379274 : Forces 13 101 14 [1,7,11,13,3,9,0,5,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step379275 : Forces 13 101 14 [1,7,11,0,3,9,13,5,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step379276 : Forces 13 101 14 [1,7,11,0,3,9,0,5,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306629 : Forces 13 101 13 [1,7,11,0,3,9,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step379273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379274⟩, True.intro⟩, True.intro⟩, step379275⟩, True.intro⟩, True.intro⟩, step379276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214105 : Forces 13 101 12 [1,7,11,0,3,9,0,5,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306629
  decide +kernel

theorem step379277 : Forces 13 101 14 [1,7,0,11,3,9,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step379278 : Forces 13 101 14 [1,7,13,11,3,9,0,5,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step379279 : Forces 13 101 14 [1,7,0,11,3,9,13,5,10,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step379280 : Forces 13 101 14 [1,7,0,11,3,9,0,5,10,13,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step306630 : Forces 13 101 13 [1,7,0,11,3,9,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step379277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379279⟩, True.intro⟩, True.intro⟩, step379280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214106 : Forces 13 101 12 [1,7,0,11,3,9,0,5,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306630
  decide +kernel

theorem step379281 : Forces 13 101 14 [1,7,0,0,3,9,11,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379282 : Forces 13 101 14 [1,7,13,0,3,9,11,5,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step379283 : Forces 13 101 14 [1,7,0,13,3,9,11,5,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step379284 : Forces 13 101 14 [1,7,0,0,3,9,11,5,10,13,4,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step306631 : Forces 13 101 13 [1,7,0,0,3,9,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step379281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379282⟩, step379283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214107 : Forces 13 101 12 [1,7,0,0,3,9,11,5,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306631
  decide +kernel

theorem step214108 : Forces 13 101 12 [1,7,0,0,3,9,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step137417 : Forces 13 101 11 [1,7,0,0,3,9,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step214104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214105⟩, step214106⟩, True.intro⟩, True.intro⟩, step214107⟩, True.intro⟩, True.intro⟩, step214108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214109 : Forces 13 101 12 [1,7,0,0,3,9,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379285 : Forces 13 101 14 [1,7,11,0,3,9,0,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379286 : Forces 13 101 14 [1,7,11,13,3,9,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379287 : Forces 13 101 14 [1,7,11,0,3,9,13,5,0,10,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step379288 : Forces 13 101 14 [1,7,11,0,3,9,0,5,13,10,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step306632 : Forces 13 101 13 [1,7,11,0,3,9,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step379285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379286⟩, True.intro⟩, True.intro⟩, step379287⟩, True.intro⟩, step379288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214110 : Forces 13 101 12 [1,7,11,0,3,9,0,5,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step306632
  decide +kernel

theorem step214111 : Forces 13 101 12 [1,7,0,11,3,9,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step214112 : Forces 13 101 12 [1,7,0,0,3,9,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step214113 : Forces 13 101 12 [1,7,0,0,3,9,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step137418 : Forces 13 101 11 [1,7,0,0,3,9,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step214109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214110⟩, step214111⟩, True.intro⟩, True.intro⟩, step214112⟩, True.intro⟩, step214113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77248 : Forces 13 101 10 [1,7,0,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step137413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137414⟩, step137415⟩, True.intro⟩, True.intro⟩, step137416⟩, True.intro⟩, step137417⟩, step137418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137419 : Forces 13 101 11 [1,7,0,0,3,0,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step214114 : Forces 13 101 12 [1,7,10,0,3,0,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step214115 : Forces 13 101 12 [1,7,10,11,3,0,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step214116 : Forces 13 101 12 [1,7,10,0,3,11,9,5,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step306633 : Forces 13 101 13 [1,7,10,0,3,0,9,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306634 : Forces 13 101 13 [1,7,10,12,3,0,9,5,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step379289 : Forces 13 101 14 [1,7,10,0,3,12,9,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step379290 : Forces 13 101 14 [1,7,10,13,3,12,9,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379291 : Forces 13 101 14 [1,7,10,0,3,12,9,5,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306635 : Forces 13 101 13 [1,7,10,0,3,12,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step379289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306636 : Forces 13 101 13 [1,7,10,0,3,0,9,5,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214117 : Forces 13 101 12 [1,7,10,0,3,0,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step306633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306634⟩, True.intro⟩, step306635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214118 : Forces 13 101 12 [1,7,10,0,3,0,9,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137420 : Forces 13 101 11 [1,7,10,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214115⟩, True.intro⟩, step214116⟩, True.intro⟩, True.intro⟩, step214117⟩, step214118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214119 : Forces 13 101 12 [1,7,0,10,3,0,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step306637 : Forces 13 101 13 [1,7,11,10,3,0,9,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step306638 : Forces 13 101 13 [1,7,11,10,3,12,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step439103 : Forces 13 101 16 [1,7,11,10,3,0,9,5,12,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step439104 : Forces 13 101 16 [1,7,11,10,3,15,9,5,12,0,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step439105 : Forces 13 101 16 [1,7,11,10,3,0,9,5,12,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step419600 : Forces 13 101 15 [1,7,11,10,3,0,9,5,12,0,4,2] [] Required := by
  refine splitGap ?_ step439103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379292 : Forces 13 101 14 [1,7,11,10,3,0,9,5,12,0,4,2] [] Required := by
  refine advance 6 8 ?_ step419600
  decide +kernel

theorem step306639 : Forces 13 101 13 [1,7,11,10,3,0,9,5,12,0,4,2] [] Required := by
  refine advance 3 5 ?_ step379292
  decide +kernel

theorem step306640 : Forces 13 101 13 [1,7,11,10,3,0,9,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214120 : Forces 13 101 12 [1,7,11,10,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306638⟩, True.intro⟩, True.intro⟩, step306639⟩, step306640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214121 : Forces 13 101 12 [1,7,0,10,3,11,9,5,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step306641 : Forces 13 101 13 [1,7,0,10,3,0,9,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306642 : Forces 13 101 13 [1,7,12,10,3,0,9,5,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step306643 : Forces 13 101 13 [1,7,0,10,3,12,9,5,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306644 : Forces 13 101 13 [1,7,0,10,3,0,9,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step214122 : Forces 13 101 12 [1,7,0,10,3,0,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step306641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306642⟩, True.intro⟩, True.intro⟩, step306643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306645 : Forces 13 101 13 [1,7,0,10,3,0,9,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447016 : Forces 13 101 17 [1,7,12,10,3,0,9,5,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447017 : Forces 13 101 17 [1,7,12,10,3,16,9,5,0,11,4,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step447018 : Forces 13 101 17 [1,7,12,10,3,0,9,5,16,11,4,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step439106 : Forces 13 101 16 [1,7,12,10,3,0,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step447016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447017⟩, True.intro⟩, True.intro⟩, step447018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419601 : Forces 13 101 15 [1,7,12,10,3,0,9,5,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439106
  decide +kernel

theorem step379293 : Forces 13 101 14 [1,7,12,10,3,0,9,5,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step419601
  decide +kernel

theorem step306646 : Forces 13 101 13 [1,7,12,10,3,0,9,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step379293
  decide +kernel

theorem step306647 : Forces 13 101 13 [1,7,0,10,3,12,9,5,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step306648 : Forces 13 101 13 [1,7,0,10,3,0,9,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step214123 : Forces 13 101 12 [1,7,0,10,3,0,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step306645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306646⟩, True.intro⟩, True.intro⟩, step306647⟩, True.intro⟩, True.intro⟩, step306648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137421 : Forces 13 101 11 [1,7,0,10,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214120⟩, True.intro⟩, True.intro⟩, step214121⟩, True.intro⟩, True.intro⟩, step214122⟩, step214123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214124 : Forces 13 101 12 [1,7,0,0,3,10,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step214125 : Forces 13 101 12 [1,7,11,0,3,10,9,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step214126 : Forces 13 101 12 [1,7,0,11,3,10,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step306649 : Forces 13 101 13 [1,7,0,0,3,10,9,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306650 : Forces 13 101 13 [1,7,12,0,3,10,9,5,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step306651 : Forces 13 101 13 [1,7,0,12,3,10,9,5,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306652 : Forces 13 101 13 [1,7,0,0,3,10,9,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step214127 : Forces 13 101 12 [1,7,0,0,3,10,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step306649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306650⟩, step306651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306653 : Forces 13 101 13 [1,7,0,0,3,10,9,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step306654 : Forces 13 101 13 [1,7,12,0,3,10,9,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step306655 : Forces 13 101 13 [1,7,0,12,3,10,9,5,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step306656 : Forces 13 101 13 [1,7,0,0,3,10,9,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step214128 : Forces 13 101 12 [1,7,0,0,3,10,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step306653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306654⟩, step306655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137422 : Forces 13 101 11 [1,7,0,0,3,10,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214125⟩, step214126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214127⟩, step214128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214129 : Forces 13 101 12 [1,7,0,0,3,0,9,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step306657 : Forces 13 101 13 [1,7,11,0,3,0,9,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306658 : Forces 13 101 13 [1,7,11,12,3,0,9,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step306659 : Forces 13 101 13 [1,7,11,0,3,12,9,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step306660 : Forces 13 101 13 [1,7,11,0,3,0,9,5,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214130 : Forces 13 101 12 [1,7,11,0,3,0,9,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step306657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306658⟩, True.intro⟩, step306659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214131 : Forces 13 101 12 [1,7,0,11,3,0,9,5,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step214132 : Forces 13 101 12 [1,7,0,0,3,11,9,5,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step214133 : Forces 13 101 12 [1,7,0,0,3,0,9,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step137423 : Forces 13 101 11 [1,7,0,0,3,0,9,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step214129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214130⟩, step214131⟩, True.intro⟩, step214132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137424 : Forces 13 101 11 [1,7,0,0,3,0,9,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step77249 : Forces 13 101 10 [1,7,0,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step137419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137420⟩, step137421⟩, True.intro⟩, step137422⟩, True.intro⟩, True.intro⟩, step137423⟩, step137424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137425 : Forces 13 101 11 [1,7,0,0,3,0,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step214134 : Forces 13 101 12 [1,7,10,0,3,0,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step214135 : Forces 13 101 12 [1,7,10,11,3,0,0,5,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step214136 : Forces 13 101 12 [1,7,10,0,3,11,0,5,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step306661 : Forces 13 101 13 [1,7,10,0,3,0,11,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306662 : Forces 13 101 13 [1,7,10,12,3,0,11,5,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step379294 : Forces 13 101 14 [1,7,10,0,3,12,11,5,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step379295 : Forces 13 101 14 [1,7,10,13,3,12,11,5,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step379296 : Forces 13 101 14 [1,7,10,0,3,12,11,5,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306663 : Forces 13 101 13 [1,7,10,0,3,12,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step379294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306664 : Forces 13 101 13 [1,7,10,0,3,0,11,5,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214137 : Forces 13 101 12 [1,7,10,0,3,0,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step306661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306662⟩, True.intro⟩, step306663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214138 : Forces 13 101 12 [1,7,10,0,3,0,0,5,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137426 : Forces 13 101 11 [1,7,10,0,3,0,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step214134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214135⟩, True.intro⟩, step214136⟩, step214137⟩, True.intro⟩, True.intro⟩, step214138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214139 : Forces 13 101 12 [1,7,0,10,3,0,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step214140 : Forces 13 101 12 [1,7,11,10,3,0,0,5,9,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482699062873103186),(555,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step214141 : Forces 13 101 12 [1,7,0,10,3,11,0,5,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step306665 : Forces 13 101 13 [1,7,0,10,3,0,11,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306666 : Forces 13 101 13 [1,7,12,10,3,0,11,5,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step306667 : Forces 13 101 13 [1,7,0,10,3,12,11,5,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306668 : Forces 13 101 13 [1,7,0,10,3,0,11,5,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step214142 : Forces 13 101 12 [1,7,0,10,3,0,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step306665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306666⟩, True.intro⟩, True.intro⟩, step306667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214143 : Forces 13 101 12 [1,7,0,10,3,0,0,5,9,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x1544831431882c518828c2),(1,p 0x79a318a)] ?_
  decide +kernel

theorem step137427 : Forces 13 101 11 [1,7,0,10,3,0,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step214139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214140⟩, True.intro⟩, True.intro⟩, step214141⟩, step214142⟩, True.intro⟩, True.intro⟩, step214143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214144 : Forces 13 101 12 [1,7,0,0,3,10,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step306669 : Forces 13 101 13 [1,7,11,0,3,10,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step306670 : Forces 13 101 13 [1,7,11,12,3,10,0,5,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step439107 : Forces 13 101 16 [1,7,11,0,3,10,12,5,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439108 : Forces 13 101 16 [1,7,11,15,3,10,12,5,9,0,4,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step439109 : Forces 13 101 16 [1,7,11,0,3,10,12,5,9,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step419602 : Forces 13 101 15 [1,7,11,0,3,10,12,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step439107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379297 : Forces 13 101 14 [1,7,11,0,3,10,12,5,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step419602
  decide +kernel

theorem step306671 : Forces 13 101 13 [1,7,11,0,3,10,12,5,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379297
  decide +kernel

theorem step306672 : Forces 13 101 13 [1,7,11,0,3,10,0,5,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214145 : Forces 13 101 12 [1,7,11,0,3,10,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step306669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306670⟩, True.intro⟩, True.intro⟩, step306671⟩, True.intro⟩, True.intro⟩, step306672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214146 : Forces 13 101 12 [1,7,0,11,3,10,0,5,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step306673 : Forces 13 101 13 [1,7,0,0,3,10,11,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439110 : Forces 13 101 16 [1,7,12,0,3,10,11,5,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439111 : Forces 13 101 16 [1,7,12,15,3,10,11,5,9,0,4,2] [] Required := by
  refine collision 0 4 5 9 35 ?_
  decide +kernel

theorem step439112 : Forces 13 101 16 [1,7,12,0,3,10,11,5,9,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step419603 : Forces 13 101 15 [1,7,12,0,3,10,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step439110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379298 : Forces 13 101 14 [1,7,12,0,3,10,11,5,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step419603
  decide +kernel

theorem step306674 : Forces 13 101 13 [1,7,12,0,3,10,11,5,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379298
  decide +kernel

theorem step306675 : Forces 13 101 13 [1,7,0,12,3,10,11,5,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306676 : Forces 13 101 13 [1,7,0,0,3,10,11,5,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step214147 : Forces 13 101 12 [1,7,0,0,3,10,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step306673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306674⟩, step306675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214148 : Forces 13 101 12 [1,7,0,0,3,10,0,5,9,11,4,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step137428 : Forces 13 101 11 [1,7,0,0,3,10,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step214144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214145⟩, step214146⟩, True.intro⟩, True.intro⟩, step214147⟩, True.intro⟩, True.intro⟩, step214148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214149 : Forces 13 101 12 [1,7,0,0,3,0,10,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step306677 : Forces 13 101 13 [1,7,11,0,3,0,10,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306678 : Forces 13 101 13 [1,7,11,12,3,0,10,5,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306679 : Forces 13 101 13 [1,7,11,0,3,12,10,5,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306680 : Forces 13 101 13 [1,7,11,0,3,0,10,5,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214150 : Forces 13 101 12 [1,7,11,0,3,0,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step306677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306678⟩, True.intro⟩, step306679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214151 : Forces 13 101 12 [1,7,0,11,3,0,10,5,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step214152 : Forces 13 101 12 [1,7,0,0,3,11,10,5,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step214153 : Forces 13 101 12 [1,7,0,0,3,0,10,5,9,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step137429 : Forces 13 101 11 [1,7,0,0,3,0,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step214149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214150⟩, step214151⟩, True.intro⟩, step214152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137430 : Forces 13 101 11 [1,7,0,0,3,0,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step77250 : Forces 13 101 10 [1,7,0,0,3,0,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step137425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137426⟩, step137427⟩, True.intro⟩, step137428⟩, step137429⟩, True.intro⟩, True.intro⟩, step137430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137431 : Forces 13 101 11 [1,7,0,0,3,0,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step137432 : Forces 13 101 11 [1,7,10,0,3,0,0,5,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step137433 : Forces 13 101 11 [1,7,0,10,3,0,0,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137434 : Forces 13 101 11 [1,7,0,0,3,10,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step137435 : Forces 13 101 11 [1,7,0,0,3,0,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step137436 : Forces 13 101 11 [1,7,0,0,3,0,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step77251 : Forces 13 101 10 [1,7,0,0,3,0,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step137431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137432⟩, step137433⟩, True.intro⟩, step137434⟩, step137435⟩, True.intro⟩, step137436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36534 : Forces 13 101 9 [1,7,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step77245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77246⟩, step77247⟩, True.intro⟩, step77248⟩, step77249⟩, True.intro⟩, step77250⟩, step77251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16389 : Forces 13 101 8 [1,7,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step36534
  decide +kernel

end Pure13L101
