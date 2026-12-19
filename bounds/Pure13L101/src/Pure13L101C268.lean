import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56588 : Forces 13 101 10 [1,5,0,0,2,0,0,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step108700 : Forces 13 101 11 [1,5,9,0,2,0,0,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step108701 : Forces 13 101 11 [1,5,9,10,2,0,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step175337 : Forces 13 101 12 [1,5,9,0,2,10,0,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step175338 : Forces 13 101 12 [1,5,9,11,2,10,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step353669 : Forces 13 101 14 [1,5,9,0,2,10,11,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353670 : Forces 13 101 14 [1,5,9,13,2,10,11,0,8,0,3,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step353671 : Forces 13 101 14 [1,5,9,0,2,10,11,13,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353672 : Forces 13 101 14 [1,5,9,0,2,10,11,0,8,13,3,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step263400 : Forces 13 101 13 [1,5,9,0,2,10,11,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step353669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353671⟩, True.intro⟩, step353672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175339 : Forces 13 101 12 [1,5,9,0,2,10,11,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263400
  decide +kernel

theorem step353673 : Forces 13 101 14 [1,5,9,0,2,10,0,11,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353674 : Forces 13 101 14 [1,5,9,13,2,10,0,11,8,0,3,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step444818 : Forces 13 101 17 [1,5,9,0,2,10,13,11,8,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444819 : Forces 13 101 17 [1,5,9,16,2,10,13,11,8,0,3,4] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step444820 : Forces 13 101 17 [1,5,9,0,2,10,13,11,8,16,3,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433073 : Forces 13 101 16 [1,5,9,0,2,10,13,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step444818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406171 : Forces 13 101 15 [1,5,9,0,2,10,13,11,8,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433073
  decide +kernel

theorem step353675 : Forces 13 101 14 [1,5,9,0,2,10,13,11,8,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406171
  decide +kernel

theorem step353676 : Forces 13 101 14 [1,5,9,0,2,10,0,11,8,13,3,4] [] Required := by
  refine priced 2 [(1,p 0x739c2908),(1,p 0x39ce)] ?_
  decide +kernel

theorem step263401 : Forces 13 101 13 [1,5,9,0,2,10,0,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step353673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353674⟩, True.intro⟩, True.intro⟩, step353675⟩, True.intro⟩, True.intro⟩, step353676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175340 : Forces 13 101 12 [1,5,9,0,2,10,0,11,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263401
  decide +kernel

theorem step175341 : Forces 13 101 12 [1,5,9,0,2,10,0,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108702 : Forces 13 101 11 [1,5,9,0,2,10,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175338⟩, True.intro⟩, True.intro⟩, step175339⟩, step175340⟩, True.intro⟩, step175341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175342 : Forces 13 101 12 [1,5,9,0,2,0,10,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175343 : Forces 13 101 12 [1,5,9,11,2,0,10,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step263402 : Forces 13 101 13 [1,5,9,0,2,11,10,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263403 : Forces 13 101 13 [1,5,9,12,2,11,10,0,8,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step444821 : Forces 13 101 17 [1,5,9,0,2,11,10,12,8,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444822 : Forces 13 101 17 [1,5,9,16,2,11,10,12,8,0,3,4] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444823 : Forces 13 101 17 [1,5,9,0,2,11,10,12,8,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433074 : Forces 13 101 16 [1,5,9,0,2,11,10,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step444821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406172 : Forces 13 101 15 [1,5,9,0,2,11,10,12,8,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433074
  decide +kernel

theorem step353677 : Forces 13 101 14 [1,5,9,0,2,11,10,12,8,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406172
  decide +kernel

theorem step263404 : Forces 13 101 13 [1,5,9,0,2,11,10,12,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353677
  decide +kernel

theorem step263405 : Forces 13 101 13 [1,5,9,0,2,11,10,0,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175344 : Forces 13 101 12 [1,5,9,0,2,11,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step263402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263404⟩, True.intro⟩, step263405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263406 : Forces 13 101 13 [1,5,9,0,2,0,10,11,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263407 : Forces 13 101 13 [1,5,9,12,2,0,10,11,8,0,3,4] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step263408 : Forces 13 101 13 [1,5,9,0,2,12,10,11,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263409 : Forces 13 101 13 [1,5,9,0,2,0,10,11,8,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175345 : Forces 13 101 12 [1,5,9,0,2,0,10,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step263406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263407⟩, True.intro⟩, step263408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175346 : Forces 13 101 12 [1,5,9,0,2,0,10,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108703 : Forces 13 101 11 [1,5,9,0,2,0,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175343⟩, True.intro⟩, step175344⟩, True.intro⟩, step175345⟩, True.intro⟩, step175346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175347 : Forces 13 101 12 [1,5,9,0,2,0,0,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175348 : Forces 13 101 12 [1,5,9,11,2,0,0,10,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step263410 : Forces 13 101 13 [1,5,9,0,2,11,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step263411 : Forces 13 101 13 [1,5,9,12,2,11,0,10,8,0,3,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444824 : Forces 13 101 17 [1,5,9,0,2,11,12,10,8,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444825 : Forces 13 101 17 [1,5,9,16,2,11,12,10,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444826 : Forces 13 101 17 [1,5,9,0,2,11,12,10,8,16,3,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433075 : Forces 13 101 16 [1,5,9,0,2,11,12,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step444824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406173 : Forces 13 101 15 [1,5,9,0,2,11,12,10,8,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433075
  decide +kernel

theorem step353678 : Forces 13 101 14 [1,5,9,0,2,11,12,10,8,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406173
  decide +kernel

theorem step263412 : Forces 13 101 13 [1,5,9,0,2,11,12,10,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353678
  decide +kernel

theorem step263413 : Forces 13 101 13 [1,5,9,0,2,11,0,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175349 : Forces 13 101 12 [1,5,9,0,2,11,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step263410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263411⟩, True.intro⟩, True.intro⟩, step263412⟩, True.intro⟩, True.intro⟩, step263413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263414 : Forces 13 101 13 [1,5,9,0,2,0,11,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263415 : Forces 13 101 13 [1,5,9,12,2,0,11,10,8,0,3,4] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step263416 : Forces 13 101 13 [1,5,9,0,2,12,11,10,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263417 : Forces 13 101 13 [1,5,9,0,2,0,11,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175350 : Forces 13 101 12 [1,5,9,0,2,0,11,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step263414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263415⟩, True.intro⟩, step263416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175351 : Forces 13 101 12 [1,5,9,0,2,0,0,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108704 : Forces 13 101 11 [1,5,9,0,2,0,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step175347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175348⟩, True.intro⟩, step175349⟩, step175350⟩, True.intro⟩, True.intro⟩, step175351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108705 : Forces 13 101 11 [1,5,9,0,2,0,0,0,8,10,3,4] [] Required := by
  refine priced 5002 [(278,p 0x5d13c731468c41852082902),(1111,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step56589 : Forces 13 101 10 [1,5,9,0,2,0,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step108700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108701⟩, True.intro⟩, step108702⟩, step108703⟩, step108704⟩, True.intro⟩, step108705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56590 : Forces 13 101 10 [1,5,0,9,2,0,0,0,8,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0x32629265344831439882c518828c2),(555,p 0x3262925d344831439882c518828c2),(556,p 0x294a2279a318a)] ?_
  decide +kernel

theorem step108706 : Forces 13 101 11 [1,5,0,0,2,9,0,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step263418 : Forces 13 101 13 [1,5,10,0,2,9,0,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step263419 : Forces 13 101 13 [1,5,10,12,2,9,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step353679 : Forces 13 101 14 [1,5,10,0,2,9,12,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353680 : Forces 13 101 14 [1,5,10,13,2,9,12,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step353681 : Forces 13 101 14 [1,5,10,0,2,9,12,13,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353682 : Forces 13 101 14 [1,5,10,0,2,9,12,0,8,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263420 : Forces 13 101 13 [1,5,10,0,2,9,12,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step353679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353681⟩, True.intro⟩, step353682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353683 : Forces 13 101 14 [1,5,10,0,2,9,0,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353684 : Forces 13 101 14 [1,5,10,13,2,9,0,12,8,0,3,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406174 : Forces 13 101 15 [1,5,10,0,2,9,13,12,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406175 : Forces 13 101 15 [1,5,10,14,2,9,13,12,8,0,3,4] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step406176 : Forces 13 101 15 [1,5,10,0,2,9,13,12,8,14,3,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step353685 : Forces 13 101 14 [1,5,10,0,2,9,13,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step406174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353686 : Forces 13 101 14 [1,5,10,0,2,9,0,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263421 : Forces 13 101 13 [1,5,10,0,2,9,0,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step353683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353684⟩, True.intro⟩, True.intro⟩, step353685⟩, True.intro⟩, True.intro⟩, step353686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263422 : Forces 13 101 13 [1,5,10,0,2,9,0,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175352 : Forces 13 101 12 [1,5,10,0,2,9,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step263418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263419⟩, True.intro⟩, True.intro⟩, step263420⟩, step263421⟩, True.intro⟩, step263422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108707 : Forces 13 101 11 [1,5,10,0,2,9,0,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175352
  decide +kernel

theorem step108708 : Forces 13 101 11 [1,5,0,10,2,9,0,0,8,0,3,4] [] Required := by
  refine priced 9997 [(476,p 0x19314932992730839439c834618830c2),(476,p 0x1931492a990730739439c82c518828c2),(2381,p 0x294a2239ce)] ?_
  decide +kernel

theorem step263423 : Forces 13 101 13 [1,5,0,0,2,9,10,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353687 : Forces 13 101 14 [1,5,12,0,2,9,10,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353688 : Forces 13 101 14 [1,5,12,13,2,9,10,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step353689 : Forces 13 101 14 [1,5,12,0,2,9,10,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step353690 : Forces 13 101 14 [1,5,12,0,2,9,10,0,8,13,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step263424 : Forces 13 101 13 [1,5,12,0,2,9,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step353687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353689⟩, True.intro⟩, step353690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353691 : Forces 13 101 14 [1,5,0,12,2,9,10,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353692 : Forces 13 101 14 [1,5,13,12,2,9,10,0,8,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step353693 : Forces 13 101 14 [1,5,0,12,2,9,10,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step353694 : Forces 13 101 14 [1,5,0,12,2,9,10,0,8,13,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step263425 : Forces 13 101 13 [1,5,0,12,2,9,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step353691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353693⟩, True.intro⟩, step353694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353695 : Forces 13 101 14 [1,5,0,0,2,9,10,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353696 : Forces 13 101 14 [1,5,13,0,2,9,10,12,8,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step406177 : Forces 13 101 15 [1,5,0,13,2,9,10,12,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406178 : Forces 13 101 15 [1,5,14,13,2,9,10,12,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406179 : Forces 13 101 15 [1,5,0,13,2,9,10,12,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step353697 : Forces 13 101 14 [1,5,0,13,2,9,10,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step406177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353698 : Forces 13 101 14 [1,5,0,0,2,9,10,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263426 : Forces 13 101 13 [1,5,0,0,2,9,10,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step353695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353696⟩, step353697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263427 : Forces 13 101 13 [1,5,0,0,2,9,10,0,8,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175353 : Forces 13 101 12 [1,5,0,0,2,9,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step263423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263424⟩, step263425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263426⟩, True.intro⟩, step263427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108709 : Forces 13 101 11 [1,5,0,0,2,9,10,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175353
  decide +kernel

theorem step263428 : Forces 13 101 13 [1,5,0,0,2,9,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step263429 : Forces 13 101 13 [1,5,12,0,2,9,0,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step263430 : Forces 13 101 13 [1,5,0,12,2,9,0,10,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step353699 : Forces 13 101 14 [1,5,0,0,2,9,12,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353700 : Forces 13 101 14 [1,5,13,0,2,9,12,10,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step353701 : Forces 13 101 14 [1,5,0,13,2,9,12,10,8,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step353702 : Forces 13 101 14 [1,5,0,0,2,9,12,10,8,13,3,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step263431 : Forces 13 101 13 [1,5,0,0,2,9,12,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step353699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353700⟩, step353701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353703 : Forces 13 101 14 [1,5,0,0,2,9,0,10,8,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353704 : Forces 13 101 14 [1,5,13,0,2,9,0,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353705 : Forces 13 101 14 [1,5,0,13,2,9,0,10,8,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step353706 : Forces 13 101 14 [1,5,0,0,2,9,13,10,8,12,3,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step263432 : Forces 13 101 13 [1,5,0,0,2,9,0,10,8,12,3,4] [] Required := by
  refine splitGap ?_ step353703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353704⟩, step353705⟩, True.intro⟩, True.intro⟩, step353706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175354 : Forces 13 101 12 [1,5,0,0,2,9,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step263428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263429⟩, step263430⟩, True.intro⟩, True.intro⟩, step263431⟩, True.intro⟩, True.intro⟩, step263432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108710 : Forces 13 101 11 [1,5,0,0,2,9,0,10,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175354
  decide +kernel

theorem step108711 : Forces 13 101 11 [1,5,0,0,2,9,0,0,8,10,3,4] [] Required := by
  refine priced 9998 [(526,p 0x65320e610728f34518828c2),(1053,p 0x4d11ce60e728d1c318818c2),(526,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step56591 : Forces 13 101 10 [1,5,0,0,2,9,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step108706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108707⟩, step108708⟩, True.intro⟩, True.intro⟩, step108709⟩, step108710⟩, True.intro⟩, step108711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108712 : Forces 13 101 11 [1,5,0,0,2,0,9,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175355 : Forces 13 101 12 [1,5,10,0,2,0,9,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175356 : Forces 13 101 12 [1,5,10,11,2,0,9,0,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step263433 : Forces 13 101 13 [1,5,10,0,2,11,9,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263434 : Forces 13 101 13 [1,5,10,12,2,11,9,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step263435 : Forces 13 101 13 [1,5,10,0,2,11,9,12,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step263436 : Forces 13 101 13 [1,5,10,0,2,11,9,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175357 : Forces 13 101 12 [1,5,10,0,2,11,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step263433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263435⟩, True.intro⟩, step263436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263437 : Forces 13 101 13 [1,5,10,0,2,0,9,11,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263438 : Forces 13 101 13 [1,5,10,12,2,0,9,11,8,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step353707 : Forces 13 101 14 [1,5,10,0,2,12,9,11,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353708 : Forces 13 101 14 [1,5,10,13,2,12,9,11,8,0,3,4] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step353709 : Forces 13 101 14 [1,5,10,0,2,12,9,11,8,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263439 : Forces 13 101 13 [1,5,10,0,2,12,9,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step353707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263440 : Forces 13 101 13 [1,5,10,0,2,0,9,11,8,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175358 : Forces 13 101 12 [1,5,10,0,2,0,9,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step263437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263438⟩, True.intro⟩, step263439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175359 : Forces 13 101 12 [1,5,10,0,2,0,9,0,8,11,3,4] [] Required := by
  refine priced 9999 [(392,p 0x2e4a0e3c731468a41852082902),(196,p 0x26420e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step108713 : Forces 13 101 11 [1,5,10,0,2,0,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175356⟩, True.intro⟩, step175357⟩, True.intro⟩, step175358⟩, True.intro⟩, step175359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175360 : Forces 13 101 12 [1,5,0,10,2,0,9,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175361 : Forces 13 101 12 [1,5,11,10,2,0,9,0,8,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step406180 : Forces 13 101 15 [1,5,0,10,2,11,9,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406181 : Forces 13 101 15 [1,5,14,10,2,11,9,0,8,0,3,4] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step406182 : Forces 13 101 15 [1,5,0,10,2,11,9,14,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step406183 : Forces 13 101 15 [1,5,0,10,2,11,9,0,8,14,3,4] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step353710 : Forces 13 101 14 [1,5,0,10,2,11,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406182⟩, True.intro⟩, step406183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263441 : Forces 13 101 13 [1,5,0,10,2,11,9,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353710
  decide +kernel

theorem step175362 : Forces 13 101 12 [1,5,0,10,2,11,9,0,8,0,3,4] [] Required := by
  refine advance 3 5 ?_ step263441
  decide +kernel

theorem step175363 : Forces 13 101 12 [1,5,0,10,2,0,9,11,8,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353711 : Forces 13 101 14 [1,5,0,10,2,0,9,0,8,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353712 : Forces 13 101 14 [1,5,13,10,2,0,9,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353713 : Forces 13 101 14 [1,5,0,10,2,13,9,0,8,11,3,4] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step353714 : Forces 13 101 14 [1,5,0,10,2,0,9,13,8,11,3,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step263442 : Forces 13 101 13 [1,5,0,10,2,0,9,0,8,11,3,4] [] Required := by
  refine splitGap ?_ step353711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353712⟩, True.intro⟩, True.intro⟩, step353713⟩, True.intro⟩, step353714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175364 : Forces 13 101 12 [1,5,0,10,2,0,9,0,8,11,3,4] [] Required := by
  refine advance 3 5 ?_ step263442
  decide +kernel

theorem step108714 : Forces 13 101 11 [1,5,0,10,2,0,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175361⟩, True.intro⟩, True.intro⟩, step175362⟩, True.intro⟩, step175363⟩, True.intro⟩, step175364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175365 : Forces 13 101 12 [1,5,0,0,2,10,9,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353715 : Forces 13 101 14 [1,5,11,0,2,10,9,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353716 : Forces 13 101 14 [1,5,11,13,2,10,9,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step353717 : Forces 13 101 14 [1,5,11,0,2,10,9,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step353718 : Forces 13 101 14 [1,5,11,0,2,10,9,0,8,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263443 : Forces 13 101 13 [1,5,11,0,2,10,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step353715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353717⟩, True.intro⟩, step353718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175366 : Forces 13 101 12 [1,5,11,0,2,10,9,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263443
  decide +kernel

theorem step406184 : Forces 13 101 15 [1,5,0,11,2,10,9,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406185 : Forces 13 101 15 [1,5,14,11,2,10,9,0,8,0,3,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step406186 : Forces 13 101 15 [1,5,0,11,2,10,9,14,8,0,3,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step406187 : Forces 13 101 15 [1,5,0,11,2,10,9,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step353719 : Forces 13 101 14 [1,5,0,11,2,10,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406186⟩, True.intro⟩, step406187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263444 : Forces 13 101 13 [1,5,0,11,2,10,9,0,8,0,3,4] [] Required := by
  refine advance 3 5 ?_ step353719
  decide +kernel

theorem step175367 : Forces 13 101 12 [1,5,0,11,2,10,9,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263444
  decide +kernel

theorem step175368 : Forces 13 101 12 [1,5,0,0,2,10,9,11,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step175369 : Forces 13 101 12 [1,5,0,0,2,10,9,0,8,11,3,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step108715 : Forces 13 101 11 [1,5,0,0,2,10,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175366⟩, step175367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175368⟩, True.intro⟩, step175369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175370 : Forces 13 101 12 [1,5,0,0,2,0,9,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step263445 : Forces 13 101 13 [1,5,11,0,2,0,9,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263446 : Forces 13 101 13 [1,5,11,12,2,0,9,10,8,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step353720 : Forces 13 101 14 [1,5,11,0,2,12,9,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353721 : Forces 13 101 14 [1,5,11,13,2,12,9,10,8,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step353722 : Forces 13 101 14 [1,5,11,0,2,12,9,10,8,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263447 : Forces 13 101 13 [1,5,11,0,2,12,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step353720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263448 : Forces 13 101 13 [1,5,11,0,2,0,9,10,8,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175371 : Forces 13 101 12 [1,5,11,0,2,0,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step263445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263446⟩, True.intro⟩, step263447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175372 : Forces 13 101 12 [1,5,0,11,2,0,9,10,8,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263449 : Forces 13 101 13 [1,5,0,0,2,11,9,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263450 : Forces 13 101 13 [1,5,12,0,2,11,9,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step263451 : Forces 13 101 13 [1,5,0,12,2,11,9,10,8,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step263452 : Forces 13 101 13 [1,5,0,0,2,11,9,10,8,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175373 : Forces 13 101 12 [1,5,0,0,2,11,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step263449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263450⟩, step263451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175374 : Forces 13 101 12 [1,5,0,0,2,0,9,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108716 : Forces 13 101 11 [1,5,0,0,2,0,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step175370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175371⟩, step175372⟩, True.intro⟩, step175373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175375 : Forces 13 101 12 [1,5,0,0,2,0,9,0,8,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175376 : Forces 13 101 12 [1,5,11,0,2,0,9,0,8,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step175377 : Forces 13 101 12 [1,5,0,11,2,0,9,0,8,10,3,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175378 : Forces 13 101 12 [1,5,0,0,2,11,9,0,8,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175379 : Forces 13 101 12 [1,5,0,0,2,0,9,11,8,10,3,4] [] Required := by
  refine priced 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step108717 : Forces 13 101 11 [1,5,0,0,2,0,9,0,8,10,3,4] [] Required := by
  refine splitGap ?_ step175375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175376⟩, step175377⟩, True.intro⟩, step175378⟩, True.intro⟩, step175379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56592 : Forces 13 101 10 [1,5,0,0,2,0,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step108712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108713⟩, step108714⟩, True.intro⟩, step108715⟩, True.intro⟩, step108716⟩, True.intro⟩, step108717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108718 : Forces 13 101 11 [1,5,0,0,2,0,0,9,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step175380 : Forces 13 101 12 [1,5,10,0,2,0,0,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175381 : Forces 13 101 12 [1,5,10,11,2,0,0,9,8,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0xc98a48c520ca6498a1cc40c61863083182),(123,p 0xc98a48c5209a6498a1cc40c61863083182),(247,p 0x32629231482699262873103186),(618,p 0x64c52499e398a)] ?_
  decide +kernel

theorem step263453 : Forces 13 101 13 [1,5,10,0,2,11,0,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step263454 : Forces 13 101 13 [1,5,10,12,2,11,0,9,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406188 : Forces 13 101 15 [1,5,10,0,2,11,12,9,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406189 : Forces 13 101 15 [1,5,10,14,2,11,12,9,8,0,3,4] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step406190 : Forces 13 101 15 [1,5,10,0,2,11,12,9,8,14,3,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step353723 : Forces 13 101 14 [1,5,10,0,2,11,12,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step406188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263455 : Forces 13 101 13 [1,5,10,0,2,11,12,9,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353723
  decide +kernel

theorem step263456 : Forces 13 101 13 [1,5,10,0,2,11,0,9,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175382 : Forces 13 101 12 [1,5,10,0,2,11,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step263453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263454⟩, True.intro⟩, True.intro⟩, step263455⟩, True.intro⟩, True.intro⟩, step263456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263457 : Forces 13 101 13 [1,5,10,0,2,0,11,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263458 : Forces 13 101 13 [1,5,10,12,2,0,11,9,8,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step353724 : Forces 13 101 14 [1,5,10,0,2,12,11,9,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353725 : Forces 13 101 14 [1,5,10,13,2,12,11,9,8,0,3,4] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step353726 : Forces 13 101 14 [1,5,10,0,2,12,11,9,8,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263459 : Forces 13 101 13 [1,5,10,0,2,12,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step353724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263460 : Forces 13 101 13 [1,5,10,0,2,0,11,9,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175383 : Forces 13 101 12 [1,5,10,0,2,0,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step263457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263458⟩, True.intro⟩, step263459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175384 : Forces 13 101 12 [1,5,10,0,2,0,0,9,8,11,3,4] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step108719 : Forces 13 101 11 [1,5,10,0,2,0,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step175380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175381⟩, True.intro⟩, step175382⟩, step175383⟩, True.intro⟩, True.intro⟩, step175384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108720 : Forces 13 101 11 [1,5,0,10,2,0,0,9,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step175385 : Forces 13 101 12 [1,5,0,0,2,10,0,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step175386 : Forces 13 101 12 [1,5,11,0,2,10,0,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175387 : Forces 13 101 12 [1,5,0,11,2,10,0,9,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step353727 : Forces 13 101 14 [1,5,0,0,2,10,11,9,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406191 : Forces 13 101 15 [1,5,13,0,2,10,11,9,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406192 : Forces 13 101 15 [1,5,13,14,2,10,11,9,8,0,3,4] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step406193 : Forces 13 101 15 [1,5,13,0,2,10,11,9,8,14,3,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353728 : Forces 13 101 14 [1,5,13,0,2,10,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step406191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353729 : Forces 13 101 14 [1,5,0,13,2,10,11,9,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step353730 : Forces 13 101 14 [1,5,0,0,2,10,11,9,8,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263461 : Forces 13 101 13 [1,5,0,0,2,10,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step353727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353728⟩, step353729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175388 : Forces 13 101 12 [1,5,0,0,2,10,11,9,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263461
  decide +kernel

theorem step175389 : Forces 13 101 12 [1,5,0,0,2,10,0,9,8,11,3,4] [] Required := by
  refine priced 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step108721 : Forces 13 101 11 [1,5,0,0,2,10,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step175385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175386⟩, step175387⟩, True.intro⟩, True.intro⟩, step175388⟩, True.intro⟩, True.intro⟩, step175389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175390 : Forces 13 101 12 [1,5,0,0,2,0,10,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175391 : Forces 13 101 12 [1,5,11,0,2,0,10,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175392 : Forces 13 101 12 [1,5,0,11,2,0,10,9,8,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263462 : Forces 13 101 13 [1,5,0,0,2,11,10,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263463 : Forces 13 101 13 [1,5,12,0,2,11,10,9,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step263464 : Forces 13 101 13 [1,5,0,12,2,11,10,9,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step263465 : Forces 13 101 13 [1,5,0,0,2,11,10,9,8,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175393 : Forces 13 101 12 [1,5,0,0,2,11,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step263462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263463⟩, step263464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175394 : Forces 13 101 12 [1,5,0,0,2,0,10,9,8,11,3,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108722 : Forces 13 101 11 [1,5,0,0,2,0,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step175390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175391⟩, step175392⟩, True.intro⟩, step175393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108723 : Forces 13 101 11 [1,5,0,0,2,0,0,9,8,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56593 : Forces 13 101 10 [1,5,0,0,2,0,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step108718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108719⟩, step108720⟩, True.intro⟩, step108721⟩, step108722⟩, True.intro⟩, True.intro⟩, step108723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56594 : Forces 13 101 10 [1,5,0,0,2,0,0,0,8,9,3,4] [] Required := by
  refine priced 33 [(1,p 0xca678e628d2c518828c2),(8,p 0x9a278c628b1c318818c2),(2,p 0x44f3463142908),(2,p 0x739c2908)] ?_
  decide +kernel

theorem step25661 : Forces 13 101 9 [1,5,0,0,2,0,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step56588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56589⟩, step56590⟩, True.intro⟩, step56591⟩, step56592⟩, step56593⟩, True.intro⟩, step56594⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
