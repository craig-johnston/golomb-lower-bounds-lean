import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98710 : Forces 13 101 10 [2,4,0,0,1,0,0,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step164721 : Forces 13 101 11 [2,4,9,0,1,0,0,0,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step164722 : Forces 13 101 11 [2,4,9,10,1,0,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step164723 : Forces 13 101 11 [2,4,9,0,1,10,0,0,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931492a990730839468c41852082902),(3,p 0x294a2239ce)] ?_
  decide +kernel

theorem step251921 : Forces 13 101 12 [2,4,9,0,1,0,10,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251922 : Forces 13 101 12 [2,4,9,11,1,0,10,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step431813 : Forces 13 101 15 [2,4,9,0,1,11,10,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431814 : Forces 13 101 15 [2,4,9,14,1,11,10,0,7,0,5,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step431815 : Forces 13 101 15 [2,4,9,0,1,11,10,14,7,0,5,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step431816 : Forces 13 101 15 [2,4,9,0,1,11,10,0,7,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403362 : Forces 13 101 14 [2,4,9,0,1,11,10,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431815⟩, True.intro⟩, step431816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348226 : Forces 13 101 13 [2,4,9,0,1,11,10,0,7,0,5,3] [] Required := by
  refine advance 1 3 ?_ step403362
  decide +kernel

theorem step251923 : Forces 13 101 12 [2,4,9,0,1,11,10,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step348226
  decide +kernel

theorem step348227 : Forces 13 101 13 [2,4,9,0,1,0,10,11,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348228 : Forces 13 101 13 [2,4,9,12,1,0,10,11,7,0,5,3] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step348229 : Forces 13 101 13 [2,4,9,0,1,12,10,11,7,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348230 : Forces 13 101 13 [2,4,9,0,1,0,10,11,7,12,5,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step251924 : Forces 13 101 12 [2,4,9,0,1,0,10,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step348227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348228⟩, True.intro⟩, step348229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251925 : Forces 13 101 12 [2,4,9,0,1,0,10,0,7,11,5,3] [] Required := by
  refine priced 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step164724 : Forces 13 101 11 [2,4,9,0,1,0,10,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step251921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251922⟩, True.intro⟩, step251923⟩, True.intro⟩, step251924⟩, True.intro⟩, step251925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251926 : Forces 13 101 12 [2,4,9,0,1,0,0,10,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step251927 : Forces 13 101 12 [2,4,9,11,1,0,0,10,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step251928 : Forces 13 101 12 [2,4,9,0,1,11,0,10,7,0,5,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520a92730939478c41862083102),(277,p 0xc98a48c520990730839468c41852082902),(1945,p 0xa52839ce)] ?_
  decide +kernel

theorem step348231 : Forces 13 101 13 [2,4,9,0,1,0,11,10,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348232 : Forces 13 101 13 [2,4,9,12,1,0,11,10,7,0,5,3] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step348233 : Forces 13 101 13 [2,4,9,0,1,12,11,10,7,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348234 : Forces 13 101 13 [2,4,9,0,1,0,11,10,7,12,5,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step251929 : Forces 13 101 12 [2,4,9,0,1,0,11,10,7,0,5,3] [] Required := by
  refine splitGap ?_ step348231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348232⟩, True.intro⟩, step348233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251930 : Forces 13 101 12 [2,4,9,0,1,0,0,10,7,11,5,3] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step164725 : Forces 13 101 11 [2,4,9,0,1,0,0,10,7,0,5,3] [] Required := by
  refine splitGap ?_ step251926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251927⟩, True.intro⟩, step251928⟩, step251929⟩, True.intro⟩, True.intro⟩, step251930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164726 : Forces 13 101 11 [2,4,9,0,1,0,0,0,7,10,5,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step98711 : Forces 13 101 10 [2,4,9,0,1,0,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step164721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164722⟩, True.intro⟩, step164723⟩, step164724⟩, step164725⟩, True.intro⟩, step164726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98712 : Forces 13 101 10 [2,4,0,9,1,0,0,0,7,0,5,3] [] Required := by
  refine priced 10004 [(122,p 0x3262926534c8314398834518828c2),(488,p 0x3262926534c831439882c518828c2),(366,p 0x32629265344831439882c518828c2),(122,p 0x3262925533c731439882c518828c2),(365,p 0xa52879a318a)] ?_
  decide +kernel

theorem step251931 : Forces 13 101 12 [2,4,0,0,1,9,0,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step348235 : Forces 13 101 13 [2,4,11,0,1,9,0,0,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348236 : Forces 13 101 13 [2,4,11,12,1,9,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step403363 : Forces 13 101 14 [2,4,11,0,1,9,12,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403364 : Forces 13 101 14 [2,4,11,13,1,9,12,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431817 : Forces 13 101 15 [2,4,11,0,1,9,12,13,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431818 : Forces 13 101 15 [2,4,11,14,1,9,12,13,7,0,5,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step431819 : Forces 13 101 15 [2,4,11,0,1,9,12,13,7,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403365 : Forces 13 101 14 [2,4,11,0,1,9,12,13,7,0,5,3] [] Required := by
  refine splitGap ?_ step431817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403366 : Forces 13 101 14 [2,4,11,0,1,9,12,0,7,13,5,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step348237 : Forces 13 101 13 [2,4,11,0,1,9,12,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step403363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403365⟩, True.intro⟩, step403366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403367 : Forces 13 101 14 [2,4,11,0,1,9,0,12,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403368 : Forces 13 101 14 [2,4,11,13,1,9,0,12,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431820 : Forces 13 101 15 [2,4,11,0,1,9,13,12,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431821 : Forces 13 101 15 [2,4,11,14,1,9,13,12,7,0,5,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step431822 : Forces 13 101 15 [2,4,11,0,1,9,13,12,7,14,5,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step403369 : Forces 13 101 14 [2,4,11,0,1,9,13,12,7,0,5,3] [] Required := by
  refine splitGap ?_ step431820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431823 : Forces 13 101 15 [2,4,11,0,1,9,0,12,7,13,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step431824 : Forces 13 101 15 [2,4,11,14,1,9,0,12,7,13,5,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step449206 : Forces 13 101 17 [2,4,11,0,1,9,14,12,7,13,5,3] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449207 : Forces 13 101 17 [2,4,11,16,1,9,14,12,7,13,5,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step444401 : Forces 13 101 16 [2,4,11,0,1,9,14,12,7,13,5,3] [] Required := by
  refine splitGap ?_ step449206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431825 : Forces 13 101 15 [2,4,11,0,1,9,14,12,7,13,5,3] [] Required := by
  refine advance 1 3 ?_ step444401
  decide +kernel

theorem step403370 : Forces 13 101 14 [2,4,11,0,1,9,0,12,7,13,5,3] [] Required := by
  refine splitGap ?_ step431823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431824⟩, True.intro⟩, True.intro⟩, step431825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348238 : Forces 13 101 13 [2,4,11,0,1,9,0,12,7,0,5,3] [] Required := by
  refine splitGap ?_ step403367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403368⟩, True.intro⟩, True.intro⟩, step403369⟩, True.intro⟩, True.intro⟩, step403370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348239 : Forces 13 101 13 [2,4,11,0,1,9,0,0,7,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step251932 : Forces 13 101 12 [2,4,11,0,1,9,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step348235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348236⟩, True.intro⟩, True.intro⟩, step348237⟩, step348238⟩, True.intro⟩, step348239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251933 : Forces 13 101 12 [2,4,0,11,1,9,0,0,7,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step348240 : Forces 13 101 13 [2,4,0,0,1,9,11,0,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403371 : Forces 13 101 14 [2,4,12,0,1,9,11,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403372 : Forces 13 101 14 [2,4,12,13,1,9,11,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step403373 : Forces 13 101 14 [2,4,12,0,1,9,11,13,7,0,5,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step403374 : Forces 13 101 14 [2,4,12,0,1,9,11,0,7,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348241 : Forces 13 101 13 [2,4,12,0,1,9,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step403371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403373⟩, True.intro⟩, step403374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348242 : Forces 13 101 13 [2,4,0,12,1,9,11,0,7,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9283894184a0a34618830c2),(834,p 0xa5284210)] ?_
  decide +kernel

theorem step403375 : Forces 13 101 14 [2,4,0,0,1,9,11,12,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403376 : Forces 13 101 14 [2,4,13,0,1,9,11,12,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step403377 : Forces 13 101 14 [2,4,0,13,1,9,11,12,7,0,5,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step403378 : Forces 13 101 14 [2,4,0,0,1,9,11,12,7,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348243 : Forces 13 101 13 [2,4,0,0,1,9,11,12,7,0,5,3] [] Required := by
  refine splitGap ?_ step403375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403376⟩, step403377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348244 : Forces 13 101 13 [2,4,0,0,1,9,11,0,7,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step251934 : Forces 13 101 12 [2,4,0,0,1,9,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step348240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348241⟩, step348242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348243⟩, True.intro⟩, step348244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348245 : Forces 13 101 13 [2,4,0,0,1,9,0,11,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348246 : Forces 13 101 13 [2,4,12,0,1,9,0,11,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step348247 : Forces 13 101 13 [2,4,0,12,1,9,0,11,7,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step403379 : Forces 13 101 14 [2,4,0,0,1,9,12,11,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431826 : Forces 13 101 15 [2,4,13,0,1,9,12,11,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431827 : Forces 13 101 15 [2,4,13,14,1,9,12,11,7,0,5,3] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step431828 : Forces 13 101 15 [2,4,13,0,1,9,12,11,7,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403380 : Forces 13 101 14 [2,4,13,0,1,9,12,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step431826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403381 : Forces 13 101 14 [2,4,0,13,1,9,12,11,7,0,5,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step403382 : Forces 13 101 14 [2,4,0,0,1,9,12,11,7,13,5,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step348248 : Forces 13 101 13 [2,4,0,0,1,9,12,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step403379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403380⟩, step403381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403383 : Forces 13 101 14 [2,4,0,0,1,9,0,11,7,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403384 : Forces 13 101 14 [2,4,13,0,1,9,0,11,7,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step403385 : Forces 13 101 14 [2,4,0,13,1,9,0,11,7,12,5,3] [] Required := by
  refine priced 9996 [(208,p 0xc94730939441c834618830c2),(625,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step403386 : Forces 13 101 14 [2,4,0,0,1,9,13,11,7,12,5,3] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step348249 : Forces 13 101 13 [2,4,0,0,1,9,0,11,7,12,5,3] [] Required := by
  refine splitGap ?_ step403383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403384⟩, step403385⟩, True.intro⟩, True.intro⟩, step403386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251935 : Forces 13 101 12 [2,4,0,0,1,9,0,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step348245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348246⟩, step348247⟩, True.intro⟩, True.intro⟩, step348248⟩, True.intro⟩, True.intro⟩, step348249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251936 : Forces 13 101 12 [2,4,0,0,1,9,0,0,7,11,5,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step164727 : Forces 13 101 11 [2,4,0,0,1,9,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step251931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251932⟩, step251933⟩, True.intro⟩, True.intro⟩, step251934⟩, step251935⟩, True.intro⟩, step251936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98713 : Forces 13 101 10 [2,4,0,0,1,9,0,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step164727
  decide +kernel

theorem step164728 : Forces 13 101 11 [2,4,0,0,1,0,9,0,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251937 : Forces 13 101 12 [2,4,10,0,1,0,9,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251938 : Forces 13 101 12 [2,4,10,11,1,0,9,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403387 : Forces 13 101 14 [2,4,10,0,1,11,9,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403388 : Forces 13 101 14 [2,4,10,13,1,11,9,0,7,0,5,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step403389 : Forces 13 101 14 [2,4,10,0,1,11,9,13,7,0,5,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step403390 : Forces 13 101 14 [2,4,10,0,1,11,9,0,7,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348250 : Forces 13 101 13 [2,4,10,0,1,11,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step403387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403389⟩, True.intro⟩, step403390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251939 : Forces 13 101 12 [2,4,10,0,1,11,9,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step348250
  decide +kernel

theorem step348251 : Forces 13 101 13 [2,4,10,0,1,0,9,11,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348252 : Forces 13 101 13 [2,4,10,12,1,0,9,11,7,0,5,3] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step444402 : Forces 13 101 16 [2,4,10,0,1,12,9,11,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444403 : Forces 13 101 16 [2,4,10,15,1,12,9,11,7,0,5,3] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step444404 : Forces 13 101 16 [2,4,10,0,1,12,9,11,7,15,5,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431829 : Forces 13 101 15 [2,4,10,0,1,12,9,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step444402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403391 : Forces 13 101 14 [2,4,10,0,1,12,9,11,7,0,5,3] [] Required := by
  refine advance 1 3 ?_ step431829
  decide +kernel

theorem step348253 : Forces 13 101 13 [2,4,10,0,1,12,9,11,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step403391
  decide +kernel

theorem step348254 : Forces 13 101 13 [2,4,10,0,1,0,9,11,7,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step251940 : Forces 13 101 12 [2,4,10,0,1,0,9,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step348251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348252⟩, True.intro⟩, step348253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251941 : Forces 13 101 12 [2,4,10,0,1,0,9,0,7,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step164729 : Forces 13 101 11 [2,4,10,0,1,0,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step251937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251938⟩, True.intro⟩, step251939⟩, True.intro⟩, step251940⟩, True.intro⟩, step251941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164730 : Forces 13 101 11 [2,4,0,10,1,0,9,0,7,0,5,3] [] Required := by
  refine priced 10000 [(556,p 0x193149324a0e4c831439882c518828c2),(555,p 0x1931492e4a0e44831439882c518828c2),(278,p 0x294a1a318a),(278,p 0x5294)] ?_
  decide +kernel

theorem step348255 : Forces 13 101 13 [2,4,0,0,1,10,9,0,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403392 : Forces 13 101 14 [2,4,12,0,1,10,9,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403393 : Forces 13 101 14 [2,4,12,13,1,10,9,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step403394 : Forces 13 101 14 [2,4,12,0,1,10,9,13,7,0,5,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step403395 : Forces 13 101 14 [2,4,12,0,1,10,9,0,7,13,5,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step348256 : Forces 13 101 13 [2,4,12,0,1,10,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step403392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403394⟩, True.intro⟩, step403395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348257 : Forces 13 101 13 [2,4,0,12,1,10,9,0,7,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step348258 : Forces 13 101 13 [2,4,0,0,1,10,9,12,7,0,5,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step348259 : Forces 13 101 13 [2,4,0,0,1,10,9,0,7,12,5,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step251942 : Forces 13 101 12 [2,4,0,0,1,10,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step348255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348256⟩, step348257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348258⟩, True.intro⟩, step348259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164731 : Forces 13 101 11 [2,4,0,0,1,10,9,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step251942
  decide +kernel

theorem step251943 : Forces 13 101 12 [2,4,0,0,1,0,9,10,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step251944 : Forces 13 101 12 [2,4,11,0,1,0,9,10,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step251945 : Forces 13 101 12 [2,4,0,11,1,0,9,10,7,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251946 : Forces 13 101 12 [2,4,0,0,1,11,9,10,7,0,5,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314816a38f34518828c2),(476,p 0x326292314814a38f2c518828c2),(953,p 0x18c6)] ?_
  decide +kernel

theorem step251947 : Forces 13 101 12 [2,4,0,0,1,0,9,10,7,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step164732 : Forces 13 101 11 [2,4,0,0,1,0,9,10,7,0,5,3] [] Required := by
  refine splitGap ?_ step251943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251944⟩, step251945⟩, True.intro⟩, step251946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164733 : Forces 13 101 11 [2,4,0,0,1,0,9,0,7,10,5,3] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98714 : Forces 13 101 10 [2,4,0,0,1,0,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step164728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164729⟩, step164730⟩, True.intro⟩, step164731⟩, True.intro⟩, step164732⟩, True.intro⟩, step164733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164734 : Forces 13 101 11 [2,4,0,0,1,0,0,9,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step164735 : Forces 13 101 11 [2,4,10,0,1,0,0,9,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step164736 : Forces 13 101 11 [2,4,0,10,1,0,0,9,7,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step348260 : Forces 13 101 13 [2,4,0,0,1,10,0,9,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348261 : Forces 13 101 13 [2,4,12,0,1,10,0,9,7,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step348262 : Forces 13 101 13 [2,4,0,12,1,10,0,9,7,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step348263 : Forces 13 101 13 [2,4,0,0,1,10,12,9,7,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step403396 : Forces 13 101 14 [2,4,0,0,1,10,0,9,7,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403397 : Forces 13 101 14 [2,4,13,0,1,10,0,9,7,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step403398 : Forces 13 101 14 [2,4,0,13,1,10,0,9,7,12,5,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step403399 : Forces 13 101 14 [2,4,0,0,1,10,13,9,7,12,5,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step348264 : Forces 13 101 13 [2,4,0,0,1,10,0,9,7,12,5,3] [] Required := by
  refine splitGap ?_ step403396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403397⟩, step403398⟩, True.intro⟩, True.intro⟩, step403399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251948 : Forces 13 101 12 [2,4,0,0,1,10,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step348260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348261⟩, step348262⟩, True.intro⟩, True.intro⟩, step348263⟩, True.intro⟩, True.intro⟩, step348264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164737 : Forces 13 101 11 [2,4,0,0,1,10,0,9,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step251948
  decide +kernel

theorem step164738 : Forces 13 101 11 [2,4,0,0,1,0,10,9,7,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164739 : Forces 13 101 11 [2,4,0,0,1,0,0,9,7,10,5,3] [] Required := by
  refine priced 5001 [(513,p 0x2a890628d2c518828c2),(128,p 0x26890628d1c318818c2)] ?_
  decide +kernel

theorem step98715 : Forces 13 101 10 [2,4,0,0,1,0,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step164734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164735⟩, step164736⟩, True.intro⟩, step164737⟩, step164738⟩, True.intro⟩, True.intro⟩, step164739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98716 : Forces 13 101 10 [2,4,0,0,1,0,0,0,7,9,5,3] [] Required := by
  refine priced 10001 [(625,p 0xcaa890628f2c518828c2),(313,p 0x9a278e628d2c318818c2),(312,p 0x9a278e628d1c318818c2),(625,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48314 : Forces 13 101 9 [2,4,0,0,1,0,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step98710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98711⟩, step98712⟩, True.intro⟩, step98713⟩, step98714⟩, step98715⟩, True.intro⟩, step98716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21130 : Forces 13 101 8 [2,4,0,0,1,0,0,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48314
  decide +kernel

theorem step98717 : Forces 13 101 10 [2,4,0,0,1,0,0,0,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step98718 : Forces 13 101 10 [2,4,9,0,1,0,0,0,0,7,5,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step98719 : Forces 13 101 10 [2,4,0,9,1,0,0,0,0,7,5,3] [] Required := by
  refine priced 10002 [(455,p 0x1965544831439882c518828c2),(454,p 0x195533c731439882c518828c2),(455,p 0x1544f34631418c6),(1363,p 0x1344f34631418c6),(1364,p 0x2239ce)] ?_
  decide +kernel

theorem step98720 : Forces 13 101 10 [2,4,0,0,1,9,0,0,0,7,5,3] [] Required := by
  refine priced 4 [(1,p 0x1744f1ce60e728b1c318818c2),(1,p 0x4d11ce71618c6)] ?_
  decide +kernel

theorem step164740 : Forces 13 101 11 [2,4,0,0,1,0,9,0,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164741 : Forces 13 101 11 [2,4,10,0,1,0,9,0,0,7,5,3] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step164742 : Forces 13 101 11 [2,4,0,10,1,0,9,0,0,7,5,3] [] Required := by
  refine priced 10000 [(1111,p 0xcae4a0e44831439882c518828c2),(556,p 0x1321081a318a)] ?_
  decide +kernel

theorem step164743 : Forces 13 101 11 [2,4,0,0,1,10,9,0,0,7,5,3] [] Required := by
  refine priced 10000 [(556,p 0x32990838d1c318818c2),(555,p 0x2e990838d1c318818c2),(1667,p 0x26990838b1c318818c2),(555,p 0x990840b1c318818c2),(1111,p 0x4c84202908)] ?_
  decide +kernel

theorem step251949 : Forces 13 101 12 [2,4,0,0,1,0,9,10,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251950 : Forces 13 101 12 [2,4,11,0,1,0,9,10,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251951 : Forces 13 101 12 [2,4,0,11,1,0,9,10,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step251952 : Forces 13 101 12 [2,4,0,0,1,11,9,10,0,7,5,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step251953 : Forces 13 101 12 [2,4,0,0,1,0,9,10,11,7,5,3] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164744 : Forces 13 101 11 [2,4,0,0,1,0,9,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step251949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251950⟩, step251951⟩, True.intro⟩, step251952⟩, True.intro⟩, True.intro⟩, step251953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164745 : Forces 13 101 11 [2,4,0,0,1,0,9,0,10,7,5,3] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98721 : Forces 13 101 10 [2,4,0,0,1,0,9,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step164740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164741⟩, step164742⟩, True.intro⟩, step164743⟩, True.intro⟩, step164744⟩, step164745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164746 : Forces 13 101 11 [2,4,0,0,1,0,0,9,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164747 : Forces 13 101 11 [2,4,10,0,1,0,0,9,0,7,5,3] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step164748 : Forces 13 101 11 [2,4,0,10,1,0,0,9,0,7,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc989415447314398834518828c2),(527,p 0xc96941344731439882c518828c2),(526,p 0x25291e318c),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step164749 : Forces 13 101 11 [2,4,0,0,1,10,0,9,0,7,5,3] [] Required := by
  refine priced 10001 [(1667,p 0xa9294111ce60e728b1c318818c2),(833,p 0x1525280e738b1c318818c2),(2500,p 0x4a521ce71618c6)] ?_
  decide +kernel

theorem step251954 : Forces 13 101 12 [2,4,0,0,1,0,10,9,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251955 : Forces 13 101 12 [2,4,11,0,1,0,10,9,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251956 : Forces 13 101 12 [2,4,0,11,1,0,10,9,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step251957 : Forces 13 101 12 [2,4,0,0,1,11,10,9,0,7,5,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step251958 : Forces 13 101 12 [2,4,0,0,1,0,10,9,11,7,5,3] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164750 : Forces 13 101 11 [2,4,0,0,1,0,10,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step251954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251955⟩, step251956⟩, True.intro⟩, step251957⟩, True.intro⟩, True.intro⟩, step251958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164751 : Forces 13 101 11 [2,4,0,0,1,0,0,9,10,7,5,3] [] Required := by
  refine priced 5001 [(513,p 0x2a890628d2c518828c2),(128,p 0x26890628d1c318818c2)] ?_
  decide +kernel

theorem step98722 : Forces 13 101 10 [2,4,0,0,1,0,0,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step164746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164747⟩, step164748⟩, True.intro⟩, step164749⟩, step164750⟩, True.intro⟩, step164751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98723 : Forces 13 101 10 [2,4,0,0,1,0,0,0,9,7,5,3] [] Required := by
  refine priced 10001 [(625,p 0xcaa890628f2c518828c2),(313,p 0x9a278e628d2c318818c2),(312,p 0x9a278e628d1c318818c2),(625,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48315 : Forces 13 101 9 [2,4,0,0,1,0,0,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step98717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98718⟩, step98719⟩, True.intro⟩, step98720⟩, step98721⟩, step98722⟩, step98723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21131 : Forces 13 101 8 [2,4,0,0,1,0,0,0,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step48315
  decide +kernel

end Pure13L101
