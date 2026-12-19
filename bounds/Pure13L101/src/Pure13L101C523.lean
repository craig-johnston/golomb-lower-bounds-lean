import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62599 : Forces 13 101 10 [1,3,0,0,5,0,0,0,7,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step62600 : Forces 13 101 10 [1,3,9,0,5,0,0,0,7,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x3262925d344731468a41852082902),(1,p 0x5a9444f3463142108),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step62601 : Forces 13 101 10 [1,3,0,9,5,0,0,0,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(185,p 0x2d4a1e318c),(556,p 0x1e318c)] ?_
  decide +kernel

theorem step115360 : Forces 13 101 11 [1,3,0,0,5,9,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step115361 : Forces 13 101 11 [1,3,10,0,5,9,0,0,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step183159 : Forces 13 101 12 [1,3,0,10,5,9,0,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step183160 : Forces 13 101 12 [1,3,11,10,5,9,0,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step270908 : Forces 13 101 13 [1,3,0,10,5,9,11,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270909 : Forces 13 101 13 [1,3,12,10,5,9,11,0,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step270910 : Forces 13 101 13 [1,3,0,10,5,9,11,12,7,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270911 : Forces 13 101 13 [1,3,0,10,5,9,11,0,7,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183161 : Forces 13 101 12 [1,3,0,10,5,9,11,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step270908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270910⟩, True.intro⟩, step270911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183162 : Forces 13 101 12 [1,3,0,10,5,9,0,11,7,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step183163 : Forces 13 101 12 [1,3,0,10,5,9,0,0,7,11,2,6] [] Required := by
  refine priced 3 [(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step115362 : Forces 13 101 11 [1,3,0,10,5,9,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183161⟩, step183162⟩, True.intro⟩, step183163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183164 : Forces 13 101 12 [1,3,0,0,5,9,10,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183165 : Forces 13 101 12 [1,3,11,0,5,9,10,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step270912 : Forces 13 101 13 [1,3,0,11,5,9,10,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270913 : Forces 13 101 13 [1,3,12,11,5,9,10,0,7,0,2,6] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step270914 : Forces 13 101 13 [1,3,0,11,5,9,10,12,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step270915 : Forces 13 101 13 [1,3,0,11,5,9,10,0,7,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183166 : Forces 13 101 12 [1,3,0,11,5,9,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step270912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270914⟩, True.intro⟩, step270915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270916 : Forces 13 101 13 [1,3,0,0,5,9,10,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359247 : Forces 13 101 14 [1,3,12,0,5,9,10,11,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359248 : Forces 13 101 14 [1,3,12,13,5,9,10,11,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step359249 : Forces 13 101 14 [1,3,12,0,5,9,10,11,7,13,2,6] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step270917 : Forces 13 101 13 [1,3,12,0,5,9,10,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step359247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270918 : Forces 13 101 13 [1,3,0,12,5,9,10,11,7,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270919 : Forces 13 101 13 [1,3,0,0,5,9,10,11,7,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183167 : Forces 13 101 12 [1,3,0,0,5,9,10,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step270916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270917⟩, step270918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183168 : Forces 13 101 12 [1,3,0,0,5,9,10,0,7,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115363 : Forces 13 101 11 [1,3,0,0,5,9,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183165⟩, step183166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183167⟩, True.intro⟩, step183168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183169 : Forces 13 101 12 [1,3,0,0,5,9,0,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183170 : Forces 13 101 12 [1,3,11,0,5,9,0,10,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step183171 : Forces 13 101 12 [1,3,0,11,5,9,0,10,7,0,2,6] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c834518828c2),(172,p 0x64c52462904c939839ca2c518828c2)] ?_
  decide +kernel

theorem step270920 : Forces 13 101 13 [1,3,0,0,5,9,11,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359250 : Forces 13 101 14 [1,3,12,0,5,9,11,10,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359251 : Forces 13 101 14 [1,3,12,13,5,9,11,10,7,0,2,6] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step359252 : Forces 13 101 14 [1,3,12,0,5,9,11,10,7,13,2,6] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step270921 : Forces 13 101 13 [1,3,12,0,5,9,11,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step359250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270922 : Forces 13 101 13 [1,3,0,12,5,9,11,10,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270923 : Forces 13 101 13 [1,3,0,0,5,9,11,10,7,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183172 : Forces 13 101 12 [1,3,0,0,5,9,11,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step270920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270921⟩, step270922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183173 : Forces 13 101 12 [1,3,0,0,5,9,0,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115364 : Forces 13 101 11 [1,3,0,0,5,9,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183170⟩, step183171⟩, True.intro⟩, True.intro⟩, step183172⟩, True.intro⟩, True.intro⟩, step183173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115365 : Forces 13 101 11 [1,3,0,0,5,9,0,0,7,10,2,6] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step62602 : Forces 13 101 10 [1,3,0,0,5,9,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115361⟩, step115362⟩, True.intro⟩, True.intro⟩, step115363⟩, step115364⟩, True.intro⟩, step115365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115366 : Forces 13 101 11 [1,3,0,0,5,0,9,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step183174 : Forces 13 101 12 [1,3,10,0,5,0,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183175 : Forces 13 101 12 [1,3,10,11,5,0,9,0,7,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270924 : Forces 13 101 13 [1,3,10,0,5,11,9,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270925 : Forces 13 101 13 [1,3,10,12,5,11,9,0,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step434443 : Forces 13 101 16 [1,3,10,0,5,11,9,12,7,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434444 : Forces 13 101 16 [1,3,10,15,5,11,9,12,7,0,2,6] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step434445 : Forces 13 101 16 [1,3,10,0,5,11,9,12,7,15,2,6] [] Required := by
  refine priced 2 [(1,p 0x2908)] ?_
  decide +kernel

theorem step409258 : Forces 13 101 15 [1,3,10,0,5,11,9,12,7,0,2,6] [] Required := by
  refine splitGap ?_ step434443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359253 : Forces 13 101 14 [1,3,10,0,5,11,9,12,7,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409258
  decide +kernel

theorem step270926 : Forces 13 101 13 [1,3,10,0,5,11,9,12,7,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359253
  decide +kernel

theorem step270927 : Forces 13 101 13 [1,3,10,0,5,11,9,0,7,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183176 : Forces 13 101 12 [1,3,10,0,5,11,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step270924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270926⟩, True.intro⟩, step270927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270928 : Forces 13 101 13 [1,3,10,0,5,0,9,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270929 : Forces 13 101 13 [1,3,10,12,5,0,9,11,7,0,2,6] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step434446 : Forces 13 101 16 [1,3,10,0,5,12,9,11,7,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434447 : Forces 13 101 16 [1,3,10,15,5,12,9,11,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step434448 : Forces 13 101 16 [1,3,10,0,5,12,9,11,7,15,2,6] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409259 : Forces 13 101 15 [1,3,10,0,5,12,9,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step434446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359254 : Forces 13 101 14 [1,3,10,0,5,12,9,11,7,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409259
  decide +kernel

theorem step270930 : Forces 13 101 13 [1,3,10,0,5,12,9,11,7,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359254
  decide +kernel

theorem step270931 : Forces 13 101 13 [1,3,10,0,5,0,9,11,7,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step183177 : Forces 13 101 12 [1,3,10,0,5,0,9,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step270928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270929⟩, True.intro⟩, step270930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183178 : Forces 13 101 12 [1,3,10,0,5,0,9,0,7,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115367 : Forces 13 101 11 [1,3,10,0,5,0,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183175⟩, True.intro⟩, step183176⟩, True.intro⟩, step183177⟩, True.intro⟩, step183178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183179 : Forces 13 101 12 [1,3,0,10,5,0,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183180 : Forces 13 101 12 [1,3,11,10,5,0,9,0,7,0,2,6] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step270932 : Forces 13 101 13 [1,3,0,10,5,11,9,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270933 : Forces 13 101 13 [1,3,12,10,5,11,9,0,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step270934 : Forces 13 101 13 [1,3,0,10,5,11,9,12,7,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270935 : Forces 13 101 13 [1,3,0,10,5,11,9,0,7,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183181 : Forces 13 101 12 [1,3,0,10,5,11,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step270932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270934⟩, True.intro⟩, step270935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183182 : Forces 13 101 12 [1,3,0,10,5,0,9,11,7,0,2,6] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step183183 : Forces 13 101 12 [1,3,0,10,5,0,9,0,7,11,2,6] [] Required := by
  refine priced 9999 [(370,p 0x325a0e4c831439882c518828c2),(556,p 0x2e4a0e44731439882c518828c2),(555,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step115368 : Forces 13 101 11 [1,3,0,10,5,0,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183180⟩, True.intro⟩, True.intro⟩, step183181⟩, True.intro⟩, step183182⟩, True.intro⟩, step183183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183184 : Forces 13 101 12 [1,3,0,0,5,10,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183185 : Forces 13 101 12 [1,3,11,0,5,10,9,0,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step270936 : Forces 13 101 13 [1,3,0,11,5,10,9,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270937 : Forces 13 101 13 [1,3,12,11,5,10,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step270938 : Forces 13 101 13 [1,3,0,11,5,10,9,12,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step270939 : Forces 13 101 13 [1,3,0,11,5,10,9,0,7,12,2,6] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step183186 : Forces 13 101 12 [1,3,0,11,5,10,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step270936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270938⟩, True.intro⟩, step270939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270940 : Forces 13 101 13 [1,3,0,0,5,10,9,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270941 : Forces 13 101 13 [1,3,12,0,5,10,9,11,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step270942 : Forces 13 101 13 [1,3,0,12,5,10,9,11,7,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270943 : Forces 13 101 13 [1,3,0,0,5,10,9,11,7,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step183187 : Forces 13 101 12 [1,3,0,0,5,10,9,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step270940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270941⟩, step270942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183188 : Forces 13 101 12 [1,3,0,0,5,10,9,0,7,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115369 : Forces 13 101 11 [1,3,0,0,5,10,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183185⟩, step183186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183187⟩, True.intro⟩, step183188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183189 : Forces 13 101 12 [1,3,0,0,5,0,9,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step270944 : Forces 13 101 13 [1,3,11,0,5,0,9,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270945 : Forces 13 101 13 [1,3,11,12,5,0,9,10,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270946 : Forces 13 101 13 [1,3,11,0,5,12,9,10,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step270947 : Forces 13 101 13 [1,3,11,0,5,0,9,10,7,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183190 : Forces 13 101 12 [1,3,11,0,5,0,9,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step270944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270945⟩, True.intro⟩, step270946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183191 : Forces 13 101 12 [1,3,0,11,5,0,9,10,7,0,2,6] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step270948 : Forces 13 101 13 [1,3,0,0,5,11,9,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270949 : Forces 13 101 13 [1,3,12,0,5,11,9,10,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step270950 : Forces 13 101 13 [1,3,0,12,5,11,9,10,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270951 : Forces 13 101 13 [1,3,0,0,5,11,9,10,7,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183192 : Forces 13 101 12 [1,3,0,0,5,11,9,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step270948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270949⟩, step270950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183193 : Forces 13 101 12 [1,3,0,0,5,0,9,10,7,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115370 : Forces 13 101 11 [1,3,0,0,5,0,9,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183190⟩, step183191⟩, True.intro⟩, step183192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115371 : Forces 13 101 11 [1,3,0,0,5,0,9,0,7,10,2,6] [] Required := by
  refine priced 10002 [(370,p 0x64b41c890628f2c518828c2),(371,p 0x5c941c88e628f2c518828c2),(1111,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step62603 : Forces 13 101 10 [1,3,0,0,5,0,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115367⟩, step115368⟩, True.intro⟩, step115369⟩, True.intro⟩, step115370⟩, True.intro⟩, step115371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115372 : Forces 13 101 11 [1,3,0,0,5,0,0,9,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step115373 : Forces 13 101 11 [1,3,10,0,5,0,0,9,7,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step115374 : Forces 13 101 11 [1,3,0,10,5,0,0,9,7,0,2,6] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c9314398834518828c2),(172,p 0x19314918a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step183194 : Forces 13 101 12 [1,3,0,0,5,10,0,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183195 : Forces 13 101 12 [1,3,11,0,5,10,0,9,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step183196 : Forces 13 101 12 [1,3,0,11,5,10,0,9,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step270952 : Forces 13 101 13 [1,3,0,0,5,10,11,9,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270953 : Forces 13 101 13 [1,3,12,0,5,10,11,9,7,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step270954 : Forces 13 101 13 [1,3,0,12,5,10,11,9,7,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270955 : Forces 13 101 13 [1,3,0,0,5,10,11,9,7,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step183197 : Forces 13 101 12 [1,3,0,0,5,10,11,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step270952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270953⟩, step270954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183198 : Forces 13 101 12 [1,3,0,0,5,10,0,9,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115375 : Forces 13 101 11 [1,3,0,0,5,10,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step183194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183195⟩, step183196⟩, True.intro⟩, True.intro⟩, step183197⟩, True.intro⟩, True.intro⟩, step183198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183199 : Forces 13 101 12 [1,3,0,0,5,0,10,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step270956 : Forces 13 101 13 [1,3,11,0,5,0,10,9,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270957 : Forces 13 101 13 [1,3,11,12,5,0,10,9,7,0,2,6] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step359255 : Forces 13 101 14 [1,3,11,0,5,12,10,9,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359256 : Forces 13 101 14 [1,3,11,13,5,12,10,9,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step359257 : Forces 13 101 14 [1,3,11,0,5,12,10,9,7,13,2,6] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step270958 : Forces 13 101 13 [1,3,11,0,5,12,10,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step359255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270959 : Forces 13 101 13 [1,3,11,0,5,0,10,9,7,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183200 : Forces 13 101 12 [1,3,11,0,5,0,10,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step270956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270957⟩, True.intro⟩, step270958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183201 : Forces 13 101 12 [1,3,0,11,5,0,10,9,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step183202 : Forces 13 101 12 [1,3,0,0,5,11,10,9,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183203 : Forces 13 101 12 [1,3,0,0,5,0,10,9,7,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115376 : Forces 13 101 11 [1,3,0,0,5,0,10,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step183199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183200⟩, step183201⟩, True.intro⟩, step183202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115377 : Forces 13 101 11 [1,3,0,0,5,0,0,9,7,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62604 : Forces 13 101 10 [1,3,0,0,5,0,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step115372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115373⟩, step115374⟩, True.intro⟩, step115375⟩, step115376⟩, True.intro⟩, True.intro⟩, step115377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62605 : Forces 13 101 10 [1,3,0,0,5,0,0,0,7,9,2,6] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step29418 : Forces 13 101 9 [1,3,0,0,5,0,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step62599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62600⟩, step62601⟩, True.intro⟩, step62602⟩, step62603⟩, step62604⟩, True.intro⟩, step62605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13506 : Forces 13 101 8 [1,3,0,0,5,0,0,0,7,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29418
  decide +kernel

theorem step13507 : Forces 13 101 8 [1,3,0,0,5,0,0,0,0,7,2,6] [] Required := by
  refine priced 10003 [(667,p 0x32ca6890628f2c518828c2),(666,p 0x2e9a278c628b1c318818c2),(667,p 0x2a8a278c628b1c318818c2),(667,p 0x113c63182108)] ?_
  decide +kernel

theorem step6381 : Forces 13 101 7 [1,3,0,0,0,5,0,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f2c518828c2),(1,p 0x64c62ccb29a641cc3cd24418820c2),(1,p 0x64c62cca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6382 : Forces 13 101 7 [1,3,6,0,0,5,0,0,0,0,2,0] [] Required := by
  refine priced 9999 [(116,p 0x32631665965324e62678e41862083102),(233,p 0x3263166595d324e62678e41862083102),(116,p 0x3263166595d324e62268c41862083102),(930,p 0x3263166574d120e61a48841842082102),(1512,p 0x32631655344739c294a),(116,p 0x19318b264210)] ?_
  decide +kernel

theorem step6383 : Forces 13 101 7 [1,3,0,6,0,5,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(217,p 0x32631665965724e622414834618830c2),(218,p 0x32631665965724e622414834518828c2),(217,p 0x3263166595d320e61e314824418820c2),(218,p 0x3263166594d320e61e314824418820c2),(434,p 0x3263166574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step6384 : Forces 13 101 7 [1,3,0,0,6,5,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(357,p 0x32631665965724e612728f34618830c2),(238,p 0x32631665965324e610728f34618830c2),(595,p 0x3263166574d120e60e728d1c318818c2),(120,p 0x19318b32aa688e730b1c318818c2),(238,p 0x64c62cba688e73891c318818c2)] ?_
  decide +kernel

theorem step6385 : Forces 13 101 7 [1,3,0,0,0,5,6,0,0,0,2,0] [] Required := by
  refine priced 10000 [(196,p 0x32631665964c41c620c4d13c718838c2),(980,p 0x3263166594c941c420c3cd24418820c2),(393,p 0x3263166534c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step13508 : Forces 13 101 8 [1,3,0,0,0,5,0,6,0,0,2,0] [7] Required := by
  refine priced 18 [(1,p 0x32631665931282649cc44f2c518828c2),(1,p 0x32631665925282641cc3cd24418820c2),(1,p 0x32631665325282239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13509 : Forces 13 101 8 [1,3,7,0,0,5,0,6,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x19318b32c98941524e62268c41852082902),(222,p 0x19318b32c98941324e62268c41852082902),(126,p 0x19318b32c96941320e62268a41852082902),(159,p 0x19318b32b94941320e62258a41852082902),(601,p 0x64c62cca64a504483986922106),(32,p 0x19318b32992940839c5922106),(31,p 0x64c62ca92948839c294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step13510 : Forces 13 101 8 [1,3,0,7,0,5,0,6,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x19318b32c98941724e622414834518828c2),(117,p 0x19318b32c96941320e61e39482c518820c2),(118,p 0x19318b32c92941320e61e39482c418820c2),(118,p 0x19318b32c92941320e61e314824418820c2),(117,p 0x19318b32c92941120e61e314824418820c2),(353,p 0x19318b32b92941120e61a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step13511 : Forces 13 101 8 [1,3,0,0,7,5,0,6,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b32c98941324e610728f2c518828c2),(834,p 0xc98c5994c94a088e730b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step13512 : Forces 13 101 8 [1,3,0,0,0,5,7,6,0,0,2,0] [] Required := by
  refine priced 10004 [(74,p 0x19318b32c98940b49c5a4c4512c418820c2),(147,p 0x19318b32c92940949c4a4c44d24418820c2),(1029,p 0x19318b32b92940949c4a4c44d24418820c2),(147,p 0xc98c5995c94a04a4e3cd24418820c2),(515,p 0x64c62cca64a5034b1c318818c2),(367,p 0xc98c58b5282108)] ?_
  decide +kernel

theorem step13513 : Forces 13 101 8 [1,3,0,0,0,5,0,6,7,0,2,0] [] Required := by
  refine priced 10001 [(857,p 0x19318b32629231482649cc44f2c518828c2),(286,p 0x19318b3262922d482649cc44b24418820c2)] ?_
  decide +kernel

theorem step13514 : Forces 13 101 8 [1,3,0,0,0,5,0,6,0,7,2,0] [] Required := by
  refine priced 9997 [(45,p 0x19318b18c51931282e59cc4d13c618830c2),(128,p 0x19318b18c51931282e59cc45134618830c2),(45,p 0x19318b18c51931282a51cc44f34618830c2),(21,p 0x19318b18c51931282241cc44f34418820c2),(12,p 0x19318b18c51931282241cc44d24418820c2),(145,p 0x19318b18c51931282241cc3cd24418820c2),(160,p 0x19318b18c51929282241cc3cd24418820c2),(602,p 0x19318b18c51729282241cc3cd24418820c2),(21,p 0x19318b18c51729282241cc3cd24318818c2),(157,p 0x19318b18c51729282241cc3cd1c318818c2),(20,p 0x19318b18c51725282241cc3cd1c318818c2),(140,p 0x64c62c63142d292241cc3cd1c318818c2),(66,p 0x64c62c631425292241cc3491c318818c2),(140,p 0x64c62c631425291e39cc3491c318818c2),(3298,p 0x6318)] ?_
  decide +kernel

theorem step29419 : Forces 13 101 9 [1,3,0,0,0,5,0,6,0,0,2,7] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29420 : Forces 13 101 9 [1,3,8,0,0,5,0,6,0,0,2,7] [] Required := by
  refine priced 9999 [(376,p 0x32c98941324e62268c41862083102),(108,p 0x32c96941120e61a68841842082102),(484,p 0x32b92941120e61a68841842082102),(107,p 0x32b92941120e61a58841842082102),(1398,p 0x2e99294111ce61a2108)] ?_
  decide +kernel

theorem step115378 : Forces 13 101 11 [1,3,0,8,0,5,0,6,0,0,2,7] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115379 : Forces 13 101 11 [1,3,10,8,0,5,0,6,0,0,2,7] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step115380 : Forces 13 101 11 [1,3,0,8,10,5,0,6,0,0,2,7] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step183204 : Forces 13 101 12 [1,3,0,8,0,5,10,6,0,0,2,7] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183205 : Forces 13 101 12 [1,3,11,8,0,5,10,6,0,0,2,7] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183206 : Forces 13 101 12 [1,3,0,8,11,5,10,6,0,0,2,7] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183207 : Forces 13 101 12 [1,3,0,8,0,5,10,6,11,0,2,7] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520628e2d4626414834618830c2),(152,p 0x3262922d4822314824418820c2),(909,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step270960 : Forces 13 101 13 [1,3,0,8,0,5,10,6,0,11,2,7] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step270961 : Forces 13 101 13 [1,3,12,8,0,5,10,6,0,11,2,7] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step270962 : Forces 13 101 13 [1,3,0,8,12,5,10,6,0,11,2,7] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270963 : Forces 13 101 13 [1,3,0,8,0,5,10,6,12,11,2,7] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183208 : Forces 13 101 12 [1,3,0,8,0,5,10,6,0,11,2,7] [] Required := by
  refine splitGap ?_ step270960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270961⟩, True.intro⟩, step270962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115381 : Forces 13 101 11 [1,3,0,8,0,5,10,6,0,0,2,7] [] Required := by
  refine splitGap ?_ step183204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183205⟩, True.intro⟩, step183206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183207⟩, step183208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115382 : Forces 13 101 11 [1,3,0,8,0,5,0,6,10,0,2,7] [] Required := by
  refine priced 25 [(1,p 0x19314918a41524e626394834618830c2),(1,p 0x19314916a41324e61e31482c418820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step183209 : Forces 13 101 12 [1,3,0,8,0,5,0,6,0,10,2,7] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183210 : Forces 13 101 12 [1,3,11,8,0,5,0,6,0,10,2,7] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step183211 : Forces 13 101 12 [1,3,0,8,11,5,0,6,0,10,2,7] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step359258 : Forces 13 101 14 [1,3,0,8,0,5,11,6,0,10,2,7] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359259 : Forces 13 101 14 [1,3,13,8,0,5,11,6,0,10,2,7] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step359260 : Forces 13 101 14 [1,3,0,8,13,5,11,6,0,10,2,7] [] Required := by
  refine priced 10003 [(667,p 0xc98940b49c524c34618830c2),(333,p 0x2e4a5024418820c2)] ?_
  decide +kernel

theorem step359261 : Forces 13 101 14 [1,3,0,8,0,5,11,6,13,10,2,7] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step270964 : Forces 13 101 13 [1,3,0,8,0,5,11,6,0,10,2,7] [] Required := by
  refine splitGap ?_ step359258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359259⟩, True.intro⟩, step359260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183212 : Forces 13 101 12 [1,3,0,8,0,5,11,6,0,10,2,7] [] Required := by
  refine advance 9 11 ?_ step270964
  decide +kernel

theorem step183213 : Forces 13 101 12 [1,3,0,8,0,5,0,6,11,10,2,7] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115383 : Forces 13 101 11 [1,3,0,8,0,5,0,6,0,10,2,7] [] Required := by
  refine splitGap ?_ step183209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183210⟩, True.intro⟩, step183211⟩, True.intro⟩, step183212⟩, True.intro⟩, step183213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62606 : Forces 13 101 10 [1,3,0,8,0,5,0,6,0,0,2,7] [] Required := by
  refine splitGap ?_ step115378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115379⟩, True.intro⟩, step115380⟩, True.intro⟩, step115381⟩, True.intro⟩, step115382⟩, step115383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29421 : Forces 13 101 9 [1,3,0,8,0,5,0,6,0,0,2,7] [] Required := by
  refine advance 10 12 ?_ step62606
  decide +kernel

theorem step115384 : Forces 13 101 11 [1,3,0,0,8,5,0,6,0,0,2,7] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115385 : Forces 13 101 11 [1,3,10,0,8,5,0,6,0,0,2,7] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step115386 : Forces 13 101 11 [1,3,0,10,8,5,0,6,0,0,2,7] [] Required := by
  refine priced 10000 [(370,p 0x1964c4a0b92730939441c834618830c2),(556,p 0x1964b4a0990730839439c834518828c2),(741,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step115387 : Forces 13 101 11 [1,3,0,0,8,5,10,6,0,0,2,7] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step115388 : Forces 13 101 11 [1,3,0,0,8,5,0,6,10,0,2,7] [] Required := by
  refine priced 9997 [(357,p 0x19314918a41524e612729134618830c2),(714,p 0x19314918a41324e610728d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step183214 : Forces 13 101 12 [1,3,0,0,8,5,0,6,0,10,2,7] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183215 : Forces 13 101 12 [1,3,11,0,8,5,0,6,0,10,2,7] [] Required := by
  refine priced 9999 [(714,p 0x64c4a0990730839468c41852082902),(1429,p 0x264a504473982908),(357,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step183216 : Forces 13 101 12 [1,3,0,11,8,5,0,6,0,10,2,7] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step183217 : Forces 13 101 12 [1,3,0,0,8,5,11,6,0,10,2,7] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(2,p 0x992940b1c318818c2),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step183218 : Forces 13 101 12 [1,3,0,0,8,5,0,6,11,10,2,7] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115389 : Forces 13 101 11 [1,3,0,0,8,5,0,6,0,10,2,7] [] Required := by
  refine splitGap ?_ step183214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183215⟩, step183216⟩, True.intro⟩, True.intro⟩, step183217⟩, True.intro⟩, step183218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62607 : Forces 13 101 10 [1,3,0,0,8,5,0,6,0,0,2,7] [] Required := by
  refine splitGap ?_ step115384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115385⟩, step115386⟩, True.intro⟩, True.intro⟩, step115387⟩, True.intro⟩, step115388⟩, step115389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29422 : Forces 13 101 9 [1,3,0,0,8,5,0,6,0,0,2,7] [] Required := by
  refine advance 10 12 ?_ step62607
  decide +kernel

theorem step29423 : Forces 13 101 9 [1,3,0,0,0,5,8,6,0,0,2,7] [] Required := by
  refine priced 10001 [(667,p 0x32c96940949c4a4c44f24418820c2),(222,p 0x196494a04a4e3cd24418820c2),(444,p 0x194c94a04a4e3cd24418820c2),(667,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step29424 : Forces 13 101 9 [1,3,0,0,0,5,0,6,8,0,2,7] [] Required := by
  refine priced 10002 [(154,p 0x32629231482a49cc4cf34618830c2),(461,p 0x32629231482649cc44d34518828c2),(539,p 0x3262922d482649cc44d24418820c2),(308,p 0x739c18c6)] ?_
  decide +kernel

theorem step29425 : Forces 13 101 9 [1,3,0,0,0,5,0,6,0,8,2,7] [] Required := by
  refine priced 10000 [(667,p 0x192d282641cc44d24418820c2),(333,p 0x192d282241cc3cd24418820c2),(333,p 0x1729282241cc3cd24418820c2),(667,p 0x25292239cc3491c318818c2),(1333,p 0x162108)] ?_
  decide +kernel

theorem step13515 : Forces 13 101 8 [1,3,0,0,0,5,0,6,0,0,2,7] [] Required := by
  refine splitGap ?_ step29419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29420⟩, step29421⟩, step29422⟩, True.intro⟩, step29423⟩, True.intro⟩, step29424⟩, step29425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6386 : Forces 13 101 7 [1,3,0,0,0,5,0,6,0,0,2,0] [] Required := by
  refine splitGap ?_ step13508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13509⟩, step13510⟩, step13511⟩, True.intro⟩, step13512⟩, True.intro⟩, step13513⟩, step13514⟩, True.intro⟩, step13515⟩
  decide +kernel

end Pure13L101
