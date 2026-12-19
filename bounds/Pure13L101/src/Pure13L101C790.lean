import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31779 : Forces 13 101 9 [1,3,0,5,7,0,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31780 : Forces 13 101 9 [1,3,8,5,7,0,0,6,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step31781 : Forces 13 101 9 [1,3,0,5,7,8,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step67376 : Forces 13 101 10 [1,3,0,5,7,0,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67377 : Forces 13 101 10 [1,3,9,5,7,0,8,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67378 : Forces 13 101 10 [1,3,0,5,7,9,8,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step67379 : Forces 13 101 10 [1,3,0,5,7,0,8,6,9,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step67380 : Forces 13 101 10 [1,3,0,5,7,0,8,6,0,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step123249 : Forces 13 101 11 [1,3,0,5,7,0,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123250 : Forces 13 101 11 [1,3,10,5,7,0,8,6,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123251 : Forces 13 101 11 [1,3,0,5,7,10,8,6,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step123252 : Forces 13 101 11 [1,3,0,5,7,0,8,6,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step366937 : Forces 13 101 14 [1,3,0,5,7,0,8,6,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366938 : Forces 13 101 14 [1,3,13,5,7,0,8,6,0,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366939 : Forces 13 101 14 [1,3,0,5,7,13,8,6,0,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step366940 : Forces 13 101 14 [1,3,0,5,7,0,8,6,13,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286279 : Forces 13 101 13 [1,3,0,5,7,0,8,6,0,10,9,2] [] Required := by
  refine splitGap ?_ step366937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366938⟩, True.intro⟩, True.intro⟩, step366939⟩, True.intro⟩, True.intro⟩, step366940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196886 : Forces 13 101 12 [1,3,0,5,7,0,8,6,0,10,9,2] [] Required := by
  refine advance 3 5 ?_ step286279
  decide +kernel

theorem step123253 : Forces 13 101 11 [1,3,0,5,7,0,8,6,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196886
  decide +kernel

theorem step67381 : Forces 13 101 10 [1,3,0,5,7,0,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step123249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123250⟩, True.intro⟩, True.intro⟩, step123251⟩, True.intro⟩, True.intro⟩, step123252⟩, step123253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31782 : Forces 13 101 9 [1,3,0,5,7,0,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step67376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67377⟩, True.intro⟩, True.intro⟩, step67378⟩, True.intro⟩, True.intro⟩, step67379⟩, step67380⟩, step67381⟩, True.intro⟩
  decide +kernel

theorem step31783 : Forces 13 101 9 [1,3,0,5,7,0,0,6,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67382 : Forces 13 101 10 [1,3,0,5,7,0,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67383 : Forces 13 101 10 [1,3,9,5,7,0,0,6,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67384 : Forces 13 101 10 [1,3,0,5,7,9,0,6,0,8,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step67385 : Forces 13 101 10 [1,3,0,5,7,0,9,6,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67386 : Forces 13 101 10 [1,3,0,5,7,0,0,6,9,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0x3262d4316918b4154c831439882c518828c2),(555,p 0x3262d4316918b4134c831439882c518828c2),(278,p 0x3262d4316918b41344731439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step123254 : Forces 13 101 11 [1,3,0,5,7,0,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123255 : Forces 13 101 11 [1,3,10,5,7,0,0,6,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123256 : Forces 13 101 11 [1,3,0,5,7,10,0,6,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step366941 : Forces 13 101 14 [1,3,0,5,7,0,10,6,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366942 : Forces 13 101 14 [1,3,13,5,7,0,10,6,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step413103 : Forces 13 101 15 [1,3,0,5,7,13,10,6,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413104 : Forces 13 101 15 [1,3,14,5,7,13,10,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413105 : Forces 13 101 15 [1,3,0,5,7,13,10,6,14,8,9,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step366943 : Forces 13 101 14 [1,3,0,5,7,13,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step413103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366944 : Forces 13 101 14 [1,3,0,5,7,0,10,6,13,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step286280 : Forces 13 101 13 [1,3,0,5,7,0,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step366941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366942⟩, True.intro⟩, True.intro⟩, step366943⟩, True.intro⟩, True.intro⟩, step366944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196887 : Forces 13 101 12 [1,3,0,5,7,0,10,6,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step286280
  decide +kernel

theorem step123257 : Forces 13 101 11 [1,3,0,5,7,0,10,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196887
  decide +kernel

theorem step123258 : Forces 13 101 11 [1,3,0,5,7,0,0,6,10,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step67387 : Forces 13 101 10 [1,3,0,5,7,0,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step123254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123255⟩, True.intro⟩, True.intro⟩, step123256⟩, step123257⟩, True.intro⟩, step123258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31784 : Forces 13 101 9 [1,3,0,5,7,0,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step67382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67383⟩, True.intro⟩, True.intro⟩, step67384⟩, step67385⟩, True.intro⟩, step67386⟩, True.intro⟩, step67387⟩, True.intro⟩
  decide +kernel

theorem step67388 : Forces 13 101 10 [1,3,0,5,7,0,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67389 : Forces 13 101 10 [1,3,9,5,7,0,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67390 : Forces 13 101 10 [1,3,0,5,7,9,0,6,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step196888 : Forces 13 101 12 [1,3,0,5,7,0,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196889 : Forces 13 101 12 [1,3,11,5,7,0,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step196890 : Forces 13 101 12 [1,3,0,5,7,11,9,6,0,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step366945 : Forces 13 101 14 [1,3,0,5,7,0,9,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366946 : Forces 13 101 14 [1,3,13,5,7,0,9,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step366947 : Forces 13 101 14 [1,3,0,5,7,13,9,6,11,0,8,2] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step366948 : Forces 13 101 14 [1,3,0,5,7,0,9,6,11,13,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step286281 : Forces 13 101 13 [1,3,0,5,7,0,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step366945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366946⟩, True.intro⟩, True.intro⟩, step366947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196891 : Forces 13 101 12 [1,3,0,5,7,0,9,6,11,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286281
  decide +kernel

theorem step366949 : Forces 13 101 14 [1,3,0,5,7,0,9,6,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366950 : Forces 13 101 14 [1,3,13,5,7,0,9,6,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step413106 : Forces 13 101 15 [1,3,0,5,7,13,9,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413107 : Forces 13 101 15 [1,3,14,5,7,13,9,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413108 : Forces 13 101 15 [1,3,0,5,7,13,9,6,14,11,8,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step366951 : Forces 13 101 14 [1,3,0,5,7,13,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step413106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366952 : Forces 13 101 14 [1,3,0,5,7,0,9,6,13,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286282 : Forces 13 101 13 [1,3,0,5,7,0,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step366949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366950⟩, True.intro⟩, True.intro⟩, step366951⟩, True.intro⟩, True.intro⟩, step366952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196892 : Forces 13 101 12 [1,3,0,5,7,0,9,6,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step286282
  decide +kernel

theorem step123259 : Forces 13 101 11 [1,3,0,5,7,0,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step196888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196889⟩, True.intro⟩, True.intro⟩, step196890⟩, True.intro⟩, True.intro⟩, step196891⟩, step196892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67391 : Forces 13 101 10 [1,3,0,5,7,0,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123259
  decide +kernel

theorem step196893 : Forces 13 101 12 [1,3,0,5,7,0,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step196894 : Forces 13 101 12 [1,3,11,5,7,0,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step196895 : Forces 13 101 12 [1,3,0,5,7,11,0,6,9,0,8,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520a92730839441c834618830c2),(1,p 0xc98a48c520a92730839441c82c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step366953 : Forces 13 101 14 [1,3,0,5,7,0,11,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366954 : Forces 13 101 14 [1,3,13,5,7,0,11,6,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step366955 : Forces 13 101 14 [1,3,0,5,7,13,11,6,9,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step366956 : Forces 13 101 14 [1,3,0,5,7,0,11,6,9,13,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step286283 : Forces 13 101 13 [1,3,0,5,7,0,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step366953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366954⟩, True.intro⟩, True.intro⟩, step366955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196896 : Forces 13 101 12 [1,3,0,5,7,0,11,6,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286283
  decide +kernel

theorem step196897 : Forces 13 101 12 [1,3,0,5,7,0,0,6,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123260 : Forces 13 101 11 [1,3,0,5,7,0,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step196893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196894⟩, True.intro⟩, True.intro⟩, step196895⟩, step196896⟩, True.intro⟩, True.intro⟩, step196897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67392 : Forces 13 101 10 [1,3,0,5,7,0,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123260
  decide +kernel

theorem step196898 : Forces 13 101 12 [1,3,0,5,7,0,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step196899 : Forces 13 101 12 [1,3,11,5,7,0,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step366957 : Forces 13 101 14 [1,3,0,5,7,11,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step366958 : Forces 13 101 14 [1,3,13,5,7,11,0,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366959 : Forces 13 101 14 [1,3,0,5,7,11,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step366960 : Forces 13 101 14 [1,3,0,5,7,11,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step286284 : Forces 13 101 13 [1,3,0,5,7,11,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step366957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366959⟩, True.intro⟩, step366960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196900 : Forces 13 101 12 [1,3,0,5,7,11,0,6,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step286284
  decide +kernel

theorem step196901 : Forces 13 101 12 [1,3,0,5,7,0,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step196902 : Forces 13 101 12 [1,3,0,5,7,0,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123261 : Forces 13 101 11 [1,3,0,5,7,0,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step196898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196899⟩, True.intro⟩, True.intro⟩, step196900⟩, step196901⟩, True.intro⟩, step196902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67393 : Forces 13 101 10 [1,3,0,5,7,0,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123261
  decide +kernel

theorem step31785 : Forces 13 101 9 [1,3,0,5,7,0,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step67388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67389⟩, True.intro⟩, True.intro⟩, step67390⟩, step67391⟩, True.intro⟩, step67392⟩, step67393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14357 : Forces 13 101 8 [1,3,0,5,7,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step31779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31780⟩, True.intro⟩, True.intro⟩, step31781⟩, step31782⟩, True.intro⟩, step31783⟩, step31784⟩, step31785⟩, True.intro⟩
  decide +kernel

theorem step31786 : Forces 13 101 9 [1,3,0,5,0,7,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31787 : Forces 13 101 9 [1,3,8,5,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step31788 : Forces 13 101 9 [1,3,0,5,8,7,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step67394 : Forces 13 101 10 [1,3,0,5,0,7,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step67395 : Forces 13 101 10 [1,3,9,5,0,7,8,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67396 : Forces 13 101 10 [1,3,0,5,9,7,8,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step67397 : Forces 13 101 10 [1,3,0,5,0,7,8,6,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step123262 : Forces 13 101 11 [1,3,0,5,0,7,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123263 : Forces 13 101 11 [1,3,10,5,0,7,8,6,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123264 : Forces 13 101 11 [1,3,0,5,10,7,8,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step123265 : Forces 13 101 11 [1,3,0,5,0,7,8,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step123266 : Forces 13 101 11 [1,3,0,5,0,7,8,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67398 : Forces 13 101 10 [1,3,0,5,0,7,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step123262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123263⟩, True.intro⟩, step123264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123265⟩, True.intro⟩, step123266⟩, True.intro⟩
  decide +kernel

theorem step123267 : Forces 13 101 11 [1,3,0,5,0,7,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step123268 : Forces 13 101 11 [1,3,10,5,0,7,8,6,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123269 : Forces 13 101 11 [1,3,0,5,10,7,8,6,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step286285 : Forces 13 101 13 [1,3,0,5,0,7,8,6,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286286 : Forces 13 101 13 [1,3,12,5,0,7,8,6,10,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286287 : Forces 13 101 13 [1,3,0,5,12,7,8,6,10,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step286288 : Forces 13 101 13 [1,3,0,5,0,7,8,6,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step196903 : Forces 13 101 12 [1,3,0,5,0,7,8,6,10,0,9,2] [] Required := by
  refine splitGap ?_ step286285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286286⟩, True.intro⟩, step286287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123270 : Forces 13 101 11 [1,3,0,5,0,7,8,6,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196903
  decide +kernel

theorem step123271 : Forces 13 101 11 [1,3,0,5,0,7,8,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67399 : Forces 13 101 10 [1,3,0,5,0,7,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step123267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123268⟩, True.intro⟩, step123269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123270⟩, step123271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31789 : Forces 13 101 9 [1,3,0,5,0,7,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step67394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67395⟩, True.intro⟩, step67396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67397⟩, step67398⟩, step67399⟩, True.intro⟩
  decide +kernel

theorem step67400 : Forces 13 101 10 [1,3,0,5,0,7,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67401 : Forces 13 101 10 [1,3,9,5,0,7,0,6,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step67402 : Forces 13 101 10 [1,3,0,5,9,7,0,6,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step123272 : Forces 13 101 11 [1,3,0,5,0,7,9,6,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123273 : Forces 13 101 11 [1,3,10,5,0,7,9,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123274 : Forces 13 101 11 [1,3,0,5,10,7,9,6,8,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123275 : Forces 13 101 11 [1,3,0,5,0,7,9,6,8,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step196904 : Forces 13 101 12 [1,3,0,5,0,7,9,6,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196905 : Forces 13 101 12 [1,3,11,5,0,7,9,6,8,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step196906 : Forces 13 101 12 [1,3,0,5,11,7,9,6,8,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step196907 : Forces 13 101 12 [1,3,0,5,0,7,9,6,8,11,10,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step123276 : Forces 13 101 11 [1,3,0,5,0,7,9,6,8,0,10,2] [] Required := by
  refine splitGap ?_ step196904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196905⟩, True.intro⟩, step196906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67403 : Forces 13 101 10 [1,3,0,5,0,7,9,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step123272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123273⟩, True.intro⟩, step123274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123275⟩, step123276⟩, True.intro⟩
  decide +kernel

theorem step123277 : Forces 13 101 11 [1,3,0,5,0,7,0,6,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123278 : Forces 13 101 11 [1,3,10,5,0,7,0,6,8,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123279 : Forces 13 101 11 [1,3,0,5,10,7,0,6,8,9,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step123280 : Forces 13 101 11 [1,3,0,5,0,7,10,6,8,9,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step196908 : Forces 13 101 12 [1,3,0,5,0,7,0,6,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196909 : Forces 13 101 12 [1,3,11,5,0,7,0,6,8,9,10,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step196910 : Forces 13 101 12 [1,3,0,5,11,7,0,6,8,9,10,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step196911 : Forces 13 101 12 [1,3,0,5,0,7,11,6,8,9,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step123281 : Forces 13 101 11 [1,3,0,5,0,7,0,6,8,9,10,2] [] Required := by
  refine splitGap ?_ step196908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196909⟩, True.intro⟩, step196910⟩, True.intro⟩, step196911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67404 : Forces 13 101 10 [1,3,0,5,0,7,0,6,8,9,0,2] [] Required := by
  refine splitGap ?_ step123277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123278⟩, True.intro⟩, step123279⟩, True.intro⟩, step123280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123281⟩, True.intro⟩
  decide +kernel

theorem step123282 : Forces 13 101 11 [1,3,0,5,0,7,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123283 : Forces 13 101 11 [1,3,10,5,0,7,0,6,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123284 : Forces 13 101 11 [1,3,0,5,10,7,0,6,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step286289 : Forces 13 101 13 [1,3,0,5,0,7,10,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286290 : Forces 13 101 13 [1,3,12,5,0,7,10,6,8,0,9,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step286291 : Forces 13 101 13 [1,3,0,5,12,7,10,6,8,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step286292 : Forces 13 101 13 [1,3,0,5,0,7,10,6,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step196912 : Forces 13 101 12 [1,3,0,5,0,7,10,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step286289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286290⟩, True.intro⟩, step286291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123285 : Forces 13 101 11 [1,3,0,5,0,7,10,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196912
  decide +kernel

theorem step286293 : Forces 13 101 13 [1,3,0,5,0,7,0,6,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286294 : Forces 13 101 13 [1,3,12,5,0,7,0,6,8,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286295 : Forces 13 101 13 [1,3,0,5,12,7,0,6,8,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286296 : Forces 13 101 13 [1,3,0,5,0,7,12,6,8,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step196913 : Forces 13 101 12 [1,3,0,5,0,7,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step286293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286294⟩, True.intro⟩, step286295⟩, True.intro⟩, step286296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123286 : Forces 13 101 11 [1,3,0,5,0,7,0,6,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196913
  decide +kernel

theorem step67405 : Forces 13 101 10 [1,3,0,5,0,7,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step123282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123283⟩, True.intro⟩, step123284⟩, True.intro⟩, step123285⟩, True.intro⟩, True.intro⟩, step123286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31790 : Forces 13 101 9 [1,3,0,5,0,7,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step67400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67401⟩, True.intro⟩, step67402⟩, True.intro⟩, step67403⟩, True.intro⟩, True.intro⟩, step67404⟩, step67405⟩, True.intro⟩
  decide +kernel

theorem step67406 : Forces 13 101 10 [1,3,0,5,0,7,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67407 : Forces 13 101 10 [1,3,9,5,0,7,0,6,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step67408 : Forces 13 101 10 [1,3,0,5,9,7,0,6,0,8,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step123287 : Forces 13 101 11 [1,3,0,5,0,7,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123288 : Forces 13 101 11 [1,3,10,5,0,7,9,6,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123289 : Forces 13 101 11 [1,3,0,5,10,7,9,6,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123290 : Forces 13 101 11 [1,3,0,5,0,7,9,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step196914 : Forces 13 101 12 [1,3,0,5,0,7,9,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196915 : Forces 13 101 12 [1,3,11,5,0,7,9,6,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196916 : Forces 13 101 12 [1,3,0,5,11,7,9,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step196917 : Forces 13 101 12 [1,3,0,5,0,7,9,6,11,8,10,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step123291 : Forces 13 101 11 [1,3,0,5,0,7,9,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step196914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196915⟩, True.intro⟩, step196916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67409 : Forces 13 101 10 [1,3,0,5,0,7,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step123287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123288⟩, True.intro⟩, step123289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123290⟩, True.intro⟩, step123291⟩, True.intro⟩
  decide +kernel

theorem step123292 : Forces 13 101 11 [1,3,0,5,0,7,0,6,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123293 : Forces 13 101 11 [1,3,10,5,0,7,0,6,9,8,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step123294 : Forces 13 101 11 [1,3,0,5,10,7,0,6,9,8,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step123295 : Forces 13 101 11 [1,3,0,5,0,7,10,6,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step196918 : Forces 13 101 12 [1,3,0,5,0,7,0,6,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196919 : Forces 13 101 12 [1,3,11,5,0,7,0,6,9,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196920 : Forces 13 101 12 [1,3,0,5,11,7,0,6,9,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step196921 : Forces 13 101 12 [1,3,0,5,0,7,11,6,9,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step123296 : Forces 13 101 11 [1,3,0,5,0,7,0,6,9,8,10,2] [] Required := by
  refine splitGap ?_ step196918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196919⟩, True.intro⟩, step196920⟩, True.intro⟩, step196921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67410 : Forces 13 101 10 [1,3,0,5,0,7,0,6,9,8,0,2] [] Required := by
  refine splitGap ?_ step123292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123293⟩, True.intro⟩, step123294⟩, True.intro⟩, step123295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123296⟩, True.intro⟩
  decide +kernel

theorem step123297 : Forces 13 101 11 [1,3,0,5,0,7,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123298 : Forces 13 101 11 [1,3,10,5,0,7,0,6,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123299 : Forces 13 101 11 [1,3,0,5,10,7,0,6,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123300 : Forces 13 101 11 [1,3,0,5,0,7,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step286297 : Forces 13 101 13 [1,3,0,5,0,7,0,6,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286298 : Forces 13 101 13 [1,3,12,5,0,7,0,6,10,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286299 : Forces 13 101 13 [1,3,0,5,12,7,0,6,10,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step286300 : Forces 13 101 13 [1,3,0,5,0,7,12,6,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step196922 : Forces 13 101 12 [1,3,0,5,0,7,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step286297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286298⟩, True.intro⟩, step286299⟩, True.intro⟩, step286300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123301 : Forces 13 101 11 [1,3,0,5,0,7,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196922
  decide +kernel

theorem step67411 : Forces 13 101 10 [1,3,0,5,0,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step123297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123298⟩, True.intro⟩, step123299⟩, True.intro⟩, step123300⟩, True.intro⟩, step123301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31791 : Forces 13 101 9 [1,3,0,5,0,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step67406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67407⟩, True.intro⟩, step67408⟩, True.intro⟩, step67409⟩, True.intro⟩, step67410⟩, True.intro⟩, step67411⟩, True.intro⟩
  decide +kernel

theorem step67412 : Forces 13 101 10 [1,3,0,5,0,7,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67413 : Forces 13 101 10 [1,3,9,5,0,7,0,6,0,0,8,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730f18a40c51852882942),(1333,p 0x32992941120e61a2948),(667,p 0x4a52)] ?_
  decide +kernel

theorem step196923 : Forces 13 101 12 [1,3,0,5,9,7,0,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step196924 : Forces 13 101 12 [1,3,11,5,9,7,0,6,0,0,8,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step196925 : Forces 13 101 12 [1,3,0,5,9,7,11,6,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step196926 : Forces 13 101 12 [1,3,0,5,9,7,0,6,11,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step196927 : Forces 13 101 12 [1,3,0,5,9,7,0,6,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step123302 : Forces 13 101 11 [1,3,0,5,9,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step196923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196925⟩, True.intro⟩, step196926⟩, step196927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67414 : Forces 13 101 10 [1,3,0,5,9,7,0,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123302
  decide +kernel

theorem step196928 : Forces 13 101 12 [1,3,0,5,0,7,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196929 : Forces 13 101 12 [1,3,11,5,0,7,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step196930 : Forces 13 101 12 [1,3,0,5,11,7,9,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step286301 : Forces 13 101 13 [1,3,0,5,0,7,9,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286302 : Forces 13 101 13 [1,3,12,5,0,7,9,6,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286303 : Forces 13 101 13 [1,3,0,5,12,7,9,6,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286304 : Forces 13 101 13 [1,3,0,5,0,7,9,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196931 : Forces 13 101 12 [1,3,0,5,0,7,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step286301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286302⟩, True.intro⟩, step286303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286305 : Forces 13 101 13 [1,3,0,5,0,7,9,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286306 : Forces 13 101 13 [1,3,12,5,0,7,9,6,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286307 : Forces 13 101 13 [1,3,0,5,12,7,9,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step366961 : Forces 13 101 14 [1,3,0,5,0,7,9,6,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366962 : Forces 13 101 14 [1,3,13,5,0,7,9,6,12,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366963 : Forces 13 101 14 [1,3,0,5,13,7,9,6,12,11,8,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step286308 : Forces 13 101 13 [1,3,0,5,0,7,9,6,12,11,8,2] [] Required := by
  refine splitGap ?_ step366961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366962⟩, True.intro⟩, step366963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196932 : Forces 13 101 12 [1,3,0,5,0,7,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step286305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286306⟩, True.intro⟩, step286307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123303 : Forces 13 101 11 [1,3,0,5,0,7,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step196928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196929⟩, True.intro⟩, step196930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196931⟩, step196932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67415 : Forces 13 101 10 [1,3,0,5,0,7,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123303
  decide +kernel

theorem step196933 : Forces 13 101 12 [1,3,0,5,0,7,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196934 : Forces 13 101 12 [1,3,11,5,0,7,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step286309 : Forces 13 101 13 [1,3,0,5,11,7,0,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286310 : Forces 13 101 13 [1,3,12,5,11,7,0,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step286311 : Forces 13 101 13 [1,3,0,5,11,7,12,6,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step366964 : Forces 13 101 14 [1,3,0,5,11,7,0,6,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step366965 : Forces 13 101 14 [1,3,13,5,11,7,0,6,9,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366966 : Forces 13 101 14 [1,3,0,5,11,7,13,6,9,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step286312 : Forces 13 101 13 [1,3,0,5,11,7,0,6,9,12,8,2] [] Required := by
  refine splitGap ?_ step366964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196935 : Forces 13 101 12 [1,3,0,5,11,7,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step286309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286311⟩, True.intro⟩, True.intro⟩, step286312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286313 : Forces 13 101 13 [1,3,0,5,0,7,11,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286314 : Forces 13 101 13 [1,3,12,5,0,7,11,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step286315 : Forces 13 101 13 [1,3,0,5,12,7,11,6,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step366967 : Forces 13 101 14 [1,3,0,5,0,7,11,6,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366968 : Forces 13 101 14 [1,3,13,5,0,7,11,6,9,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366969 : Forces 13 101 14 [1,3,0,5,13,7,11,6,9,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step286316 : Forces 13 101 13 [1,3,0,5,0,7,11,6,9,12,8,2] [] Required := by
  refine splitGap ?_ step366967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366968⟩, True.intro⟩, step366969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196936 : Forces 13 101 12 [1,3,0,5,0,7,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step286313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286314⟩, True.intro⟩, step286315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286317 : Forces 13 101 13 [1,3,0,5,0,7,0,6,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286318 : Forces 13 101 13 [1,3,12,5,0,7,0,6,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286319 : Forces 13 101 13 [1,3,0,5,12,7,0,6,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286320 : Forces 13 101 13 [1,3,0,5,0,7,12,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step196937 : Forces 13 101 12 [1,3,0,5,0,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step286317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286318⟩, True.intro⟩, step286319⟩, True.intro⟩, step286320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123304 : Forces 13 101 11 [1,3,0,5,0,7,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step196933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196934⟩, True.intro⟩, step196935⟩, True.intro⟩, step196936⟩, True.intro⟩, True.intro⟩, step196937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67416 : Forces 13 101 10 [1,3,0,5,0,7,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123304
  decide +kernel

theorem step196938 : Forces 13 101 12 [1,3,0,5,0,7,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196939 : Forces 13 101 12 [1,3,11,5,0,7,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286321 : Forces 13 101 13 [1,3,0,5,11,7,0,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286322 : Forces 13 101 13 [1,3,12,5,11,7,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286323 : Forces 13 101 13 [1,3,0,5,11,7,12,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step286324 : Forces 13 101 13 [1,3,0,5,11,7,0,6,12,9,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step196940 : Forces 13 101 12 [1,3,0,5,11,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step286321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286323⟩, True.intro⟩, step286324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196941 : Forces 13 101 12 [1,3,0,5,0,7,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step196942 : Forces 13 101 12 [1,3,0,5,0,7,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123305 : Forces 13 101 11 [1,3,0,5,0,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step196938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196939⟩, True.intro⟩, step196940⟩, True.intro⟩, step196941⟩, True.intro⟩, step196942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67417 : Forces 13 101 10 [1,3,0,5,0,7,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123305
  decide +kernel

theorem step31792 : Forces 13 101 9 [1,3,0,5,0,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step67412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67413⟩, True.intro⟩, step67414⟩, True.intro⟩, step67415⟩, True.intro⟩, step67416⟩, step67417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14358 : Forces 13 101 8 [1,3,0,5,0,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step31786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31787⟩, True.intro⟩, step31788⟩, True.intro⟩, step31789⟩, True.intro⟩, step31790⟩, step31791⟩, step31792⟩, True.intro⟩
  decide +kernel

end Pure13L101
