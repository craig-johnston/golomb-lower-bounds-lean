import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42434 : Forces 13 101 9 [1,0,7,0,4,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step149939 : Forces 13 101 11 [1,8,7,0,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step149940 : Forces 13 101 11 [1,8,7,10,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step228824 : Forces 13 101 12 [1,8,7,0,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228825 : Forces 13 101 12 [1,8,7,11,4,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step322432 : Forces 13 101 13 [1,8,7,0,4,10,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step322433 : Forces 13 101 13 [1,8,7,12,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step389940 : Forces 13 101 14 [1,8,7,0,4,10,11,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389941 : Forces 13 101 14 [1,8,7,13,4,10,11,6,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step389942 : Forces 13 101 14 [1,8,7,0,4,10,11,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322434 : Forces 13 101 13 [1,8,7,0,4,10,11,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step389940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322435 : Forces 13 101 13 [1,8,7,0,4,10,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228826 : Forces 13 101 12 [1,8,7,0,4,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322434⟩, step322435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322436 : Forces 13 101 13 [1,8,7,0,4,10,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322437 : Forces 13 101 13 [1,8,7,12,4,10,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389943 : Forces 13 101 14 [1,8,7,0,4,10,12,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389944 : Forces 13 101 14 [1,8,7,13,4,10,12,6,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step389945 : Forces 13 101 14 [1,8,7,0,4,10,12,6,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322438 : Forces 13 101 13 [1,8,7,0,4,10,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step389943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322439 : Forces 13 101 13 [1,8,7,0,4,10,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228827 : Forces 13 101 12 [1,8,7,0,4,10,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322437⟩, True.intro⟩, True.intro⟩, step322438⟩, True.intro⟩, True.intro⟩, step322439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228828 : Forces 13 101 12 [1,8,7,0,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149941 : Forces 13 101 11 [1,8,7,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228825⟩, True.intro⟩, True.intro⟩, step228826⟩, True.intro⟩, step228827⟩, step228828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149942 : Forces 13 101 11 [1,8,7,0,4,0,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step149943 : Forces 13 101 11 [1,8,7,0,4,0,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step149944 : Forces 13 101 11 [1,8,7,0,4,0,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87845 : Forces 13 101 10 [1,8,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149940⟩, True.intro⟩, step149941⟩, step149942⟩, True.intro⟩, step149943⟩, step149944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42435 : Forces 13 101 9 [1,8,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87845
  decide +kernel

theorem step42436 : Forces 13 101 9 [1,0,7,8,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step87846 : Forces 13 101 10 [1,0,7,0,4,8,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step228829 : Forces 13 101 12 [1,9,7,0,4,8,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228830 : Forces 13 101 12 [1,9,7,11,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step228831 : Forces 13 101 12 [1,9,7,0,4,8,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228832 : Forces 13 101 12 [1,9,7,0,4,8,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228833 : Forces 13 101 12 [1,9,7,0,4,8,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149945 : Forces 13 101 11 [1,9,7,0,4,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228830⟩, True.intro⟩, True.intro⟩, step228831⟩, True.intro⟩, step228832⟩, step228833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87847 : Forces 13 101 10 [1,9,7,0,4,8,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149945
  decide +kernel

theorem step87848 : Forces 13 101 10 [1,0,7,9,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step149946 : Forces 13 101 11 [1,0,7,0,4,8,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149947 : Forces 13 101 11 [1,10,7,0,4,8,9,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step149948 : Forces 13 101 11 [1,0,7,10,4,8,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step149949 : Forces 13 101 11 [1,0,7,0,4,8,9,6,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step149950 : Forces 13 101 11 [1,0,7,0,4,8,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87849 : Forces 13 101 10 [1,0,7,0,4,8,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149947⟩, True.intro⟩, step149948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149949⟩, step149950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149951 : Forces 13 101 11 [1,0,7,0,4,8,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step389946 : Forces 13 101 14 [1,10,7,0,4,8,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389947 : Forces 13 101 14 [1,10,7,13,4,8,0,6,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step425889 : Forces 13 101 15 [1,10,7,0,4,8,13,6,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425890 : Forces 13 101 15 [1,10,7,14,4,8,13,6,9,0,3,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step425891 : Forces 13 101 15 [1,10,7,0,4,8,13,6,9,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389948 : Forces 13 101 14 [1,10,7,0,4,8,13,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step425889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389949 : Forces 13 101 14 [1,10,7,0,4,8,0,6,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step322440 : Forces 13 101 13 [1,10,7,0,4,8,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step389946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389947⟩, True.intro⟩, True.intro⟩, step389948⟩, True.intro⟩, True.intro⟩, step389949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228834 : Forces 13 101 12 [1,10,7,0,4,8,0,6,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322440
  decide +kernel

theorem step149952 : Forces 13 101 11 [1,10,7,0,4,8,0,6,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228834
  decide +kernel

theorem step149953 : Forces 13 101 11 [1,0,7,10,4,8,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step149954 : Forces 13 101 11 [1,0,7,0,4,8,10,6,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step149955 : Forces 13 101 11 [1,0,7,0,4,8,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87850 : Forces 13 101 10 [1,0,7,0,4,8,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149952⟩, True.intro⟩, step149953⟩, True.intro⟩, True.intro⟩, step149954⟩, True.intro⟩, True.intro⟩, step149955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87851 : Forces 13 101 10 [1,0,7,0,4,8,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42437 : Forces 13 101 9 [1,0,7,0,4,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87847⟩, True.intro⟩, step87848⟩, True.intro⟩, True.intro⟩, step87849⟩, True.intro⟩, step87850⟩, step87851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87852 : Forces 13 101 10 [1,0,7,0,4,0,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step228835 : Forces 13 101 12 [1,9,7,0,4,0,8,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step322441 : Forces 13 101 13 [1,9,7,11,4,0,8,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322442 : Forces 13 101 13 [1,9,7,11,4,12,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step322443 : Forces 13 101 13 [1,9,7,11,4,0,8,6,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step322444 : Forces 13 101 13 [1,9,7,11,4,0,8,6,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228836 : Forces 13 101 12 [1,9,7,11,4,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322442⟩, True.intro⟩, True.intro⟩, step322443⟩, step322444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322445 : Forces 13 101 13 [1,9,7,0,4,11,8,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step322446 : Forces 13 101 13 [1,9,7,12,4,11,8,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step389950 : Forces 13 101 14 [1,9,7,0,4,11,8,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389951 : Forces 13 101 14 [1,9,7,13,4,11,8,6,12,0,3,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step389952 : Forces 13 101 14 [1,9,7,0,4,11,8,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322447 : Forces 13 101 13 [1,9,7,0,4,11,8,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step389950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322448 : Forces 13 101 13 [1,9,7,0,4,11,8,6,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228837 : Forces 13 101 12 [1,9,7,0,4,11,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322447⟩, step322448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228838 : Forces 13 101 12 [1,9,7,0,4,0,8,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228839 : Forces 13 101 12 [1,9,7,0,4,0,8,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149956 : Forces 13 101 11 [1,9,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228836⟩, True.intro⟩, step228837⟩, True.intro⟩, True.intro⟩, step228838⟩, step228839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87853 : Forces 13 101 10 [1,9,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149956
  decide +kernel

theorem step87854 : Forces 13 101 10 [1,0,7,9,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step149957 : Forces 13 101 11 [1,0,7,0,4,9,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149958 : Forces 13 101 11 [1,10,7,0,4,9,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step149959 : Forces 13 101 11 [1,0,7,10,4,9,8,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step149960 : Forces 13 101 11 [1,0,7,0,4,9,8,6,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step149961 : Forces 13 101 11 [1,0,7,0,4,9,8,6,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87855 : Forces 13 101 10 [1,0,7,0,4,9,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149958⟩, True.intro⟩, step149959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149960⟩, step149961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149962 : Forces 13 101 11 [1,0,7,0,4,0,8,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step322449 : Forces 13 101 13 [1,10,7,0,4,0,8,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322450 : Forces 13 101 13 [1,10,7,12,4,0,8,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step389953 : Forces 13 101 14 [1,10,7,0,4,12,8,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389954 : Forces 13 101 14 [1,10,7,13,4,12,8,6,9,0,3,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step389955 : Forces 13 101 14 [1,10,7,0,4,12,8,6,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step322451 : Forces 13 101 13 [1,10,7,0,4,12,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step389953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322452 : Forces 13 101 13 [1,10,7,0,4,0,8,6,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228840 : Forces 13 101 12 [1,10,7,0,4,0,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step322449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322450⟩, True.intro⟩, step322451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149963 : Forces 13 101 11 [1,10,7,0,4,0,8,6,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228840
  decide +kernel

theorem step149964 : Forces 13 101 11 [1,0,7,10,4,0,8,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step149965 : Forces 13 101 11 [1,0,7,0,4,10,8,6,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step149966 : Forces 13 101 11 [1,0,7,0,4,0,8,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87856 : Forces 13 101 10 [1,0,7,0,4,0,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149963⟩, True.intro⟩, step149964⟩, True.intro⟩, step149965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87857 : Forces 13 101 10 [1,0,7,0,4,0,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42438 : Forces 13 101 9 [1,0,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87853⟩, True.intro⟩, step87854⟩, True.intro⟩, step87855⟩, True.intro⟩, True.intro⟩, step87856⟩, step87857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87858 : Forces 13 101 10 [1,0,7,0,4,0,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step228841 : Forces 13 101 12 [1,9,7,0,4,0,0,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228842 : Forces 13 101 12 [1,9,7,11,4,0,0,6,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step322453 : Forces 13 101 13 [1,9,7,0,4,11,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322454 : Forces 13 101 13 [1,9,7,12,4,11,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step389956 : Forces 13 101 14 [1,9,7,0,4,11,12,6,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389957 : Forces 13 101 14 [1,9,7,13,4,11,12,6,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step389958 : Forces 13 101 14 [1,9,7,0,4,11,12,6,8,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322455 : Forces 13 101 13 [1,9,7,0,4,11,12,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step389956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322456 : Forces 13 101 13 [1,9,7,0,4,11,0,6,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228843 : Forces 13 101 12 [1,9,7,0,4,11,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step322453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322454⟩, True.intro⟩, True.intro⟩, step322455⟩, True.intro⟩, True.intro⟩, step322456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228844 : Forces 13 101 12 [1,9,7,0,4,0,11,6,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228845 : Forces 13 101 12 [1,9,7,0,4,0,0,6,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149967 : Forces 13 101 11 [1,9,7,0,4,0,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step228841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228842⟩, True.intro⟩, step228843⟩, step228844⟩, True.intro⟩, True.intro⟩, step228845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87859 : Forces 13 101 10 [1,9,7,0,4,0,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149967
  decide +kernel

theorem step87860 : Forces 13 101 10 [1,0,7,9,4,0,0,6,8,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step149968 : Forces 13 101 11 [1,0,7,0,4,9,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step322457 : Forces 13 101 13 [1,10,7,0,4,9,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322458 : Forces 13 101 13 [1,10,7,12,4,9,0,6,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step322459 : Forces 13 101 13 [1,10,7,0,4,9,12,6,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step322460 : Forces 13 101 13 [1,10,7,0,4,9,0,6,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228846 : Forces 13 101 12 [1,10,7,0,4,9,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step322457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322458⟩, True.intro⟩, True.intro⟩, step322459⟩, True.intro⟩, True.intro⟩, step322460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149969 : Forces 13 101 11 [1,10,7,0,4,9,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228846
  decide +kernel

theorem step149970 : Forces 13 101 11 [1,0,7,10,4,9,0,6,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step149971 : Forces 13 101 11 [1,0,7,0,4,9,10,6,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step149972 : Forces 13 101 11 [1,0,7,0,4,9,0,6,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87861 : Forces 13 101 10 [1,0,7,0,4,9,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step149968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149969⟩, True.intro⟩, step149970⟩, True.intro⟩, True.intro⟩, step149971⟩, True.intro⟩, True.intro⟩, step149972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87862 : Forces 13 101 10 [1,0,7,0,4,0,9,6,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step87863 : Forces 13 101 10 [1,0,7,0,4,0,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42439 : Forces 13 101 9 [1,0,7,0,4,0,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step87858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87859⟩, True.intro⟩, step87860⟩, True.intro⟩, step87861⟩, step87862⟩, True.intro⟩, True.intro⟩, step87863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87864 : Forces 13 101 10 [1,0,7,0,4,0,0,6,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step87865 : Forces 13 101 10 [1,9,7,0,4,0,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0x99294113463142908),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step87866 : Forces 13 101 10 [1,0,7,9,4,0,0,6,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step87867 : Forces 13 101 10 [1,0,7,0,4,9,0,6,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step149973 : Forces 13 101 11 [1,0,7,0,4,0,9,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step149974 : Forces 13 101 11 [1,10,7,0,4,0,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step149975 : Forces 13 101 11 [1,0,7,10,4,0,9,6,0,8,3,2] [] Required := by
  refine priced 10000 [(221,p 0x64c4a0624e44831441881cc3162882),(441,p 0x64c4a0524e44831441881cc3162882),(220,p 0x64c4a0524e448314398818c3162882),(736,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step322461 : Forces 13 101 13 [1,0,7,0,4,10,9,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step322462 : Forces 13 101 13 [1,12,7,0,4,10,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step322463 : Forces 13 101 13 [1,0,7,12,4,10,9,6,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step322464 : Forces 13 101 13 [1,0,7,0,4,10,9,6,12,8,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step228847 : Forces 13 101 12 [1,0,7,0,4,10,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step322461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322462⟩, True.intro⟩, step322463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149976 : Forces 13 101 11 [1,0,7,0,4,10,9,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step228847
  decide +kernel

theorem step149977 : Forces 13 101 11 [1,0,7,0,4,0,9,6,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87868 : Forces 13 101 10 [1,0,7,0,4,0,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step149973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149974⟩, True.intro⟩, step149975⟩, True.intro⟩, step149976⟩, True.intro⟩, True.intro⟩, step149977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87869 : Forces 13 101 10 [1,0,7,0,4,0,0,6,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42440 : Forces 13 101 9 [1,0,7,0,4,0,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step87864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87865⟩, True.intro⟩, step87866⟩, True.intro⟩, step87867⟩, step87868⟩, True.intro⟩, step87869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19165 : Forces 13 101 8 [1,0,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42435⟩, True.intro⟩, step42436⟩, True.intro⟩, step42437⟩, step42438⟩, True.intro⟩, step42439⟩, step42440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42441 : Forces 13 101 9 [1,0,0,7,4,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step149978 : Forces 13 101 11 [1,8,0,7,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step149979 : Forces 13 101 11 [1,8,10,7,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step149980 : Forces 13 101 11 [1,8,0,7,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step322465 : Forces 13 101 13 [1,8,0,7,4,0,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322466 : Forces 13 101 13 [1,8,12,7,4,0,10,6,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32c98940949c89062873103186)] ?_
  decide +kernel

theorem step322467 : Forces 13 101 13 [1,8,0,7,4,12,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step389959 : Forces 13 101 14 [1,8,0,7,4,0,10,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389960 : Forces 13 101 14 [1,8,13,7,4,0,10,6,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step389961 : Forces 13 101 14 [1,8,0,7,4,13,10,6,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step389962 : Forces 13 101 14 [1,8,0,7,4,0,10,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322468 : Forces 13 101 13 [1,8,0,7,4,0,10,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step389959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389960⟩, True.intro⟩, True.intro⟩, step389961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389963 : Forces 13 101 14 [1,8,0,7,4,0,10,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389964 : Forces 13 101 14 [1,8,13,7,4,0,10,6,0,12,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98940949c89062873103186)] ?_
  decide +kernel

theorem step389965 : Forces 13 101 14 [1,8,0,7,4,13,10,6,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step389966 : Forces 13 101 14 [1,8,0,7,4,0,10,6,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step322469 : Forces 13 101 13 [1,8,0,7,4,0,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step389963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389964⟩, True.intro⟩, True.intro⟩, step389965⟩, True.intro⟩, True.intro⟩, step389966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228848 : Forces 13 101 12 [1,8,0,7,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322466⟩, True.intro⟩, True.intro⟩, step322467⟩, True.intro⟩, True.intro⟩, step322468⟩, step322469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149981 : Forces 13 101 11 [1,8,0,7,4,0,10,6,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step228848
  decide +kernel

theorem step149982 : Forces 13 101 11 [1,8,0,7,4,0,0,6,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c8314418834518828c2),(527,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step322470 : Forces 13 101 13 [1,8,0,7,4,0,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step322471 : Forces 13 101 13 [1,8,12,7,4,0,0,6,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step322472 : Forces 13 101 13 [1,8,0,7,4,12,0,6,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839439c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step425892 : Forces 13 101 15 [1,8,0,7,4,0,12,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425893 : Forces 13 101 15 [1,8,14,7,4,0,12,6,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98940949c89062873103186)] ?_
  decide +kernel

theorem step425894 : Forces 13 101 15 [1,8,0,7,4,14,12,6,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step425895 : Forces 13 101 15 [1,8,0,7,4,0,12,6,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step389967 : Forces 13 101 14 [1,8,0,7,4,0,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step425892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425893⟩, True.intro⟩, True.intro⟩, step425894⟩, True.intro⟩, True.intro⟩, step425895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322473 : Forces 13 101 13 [1,8,0,7,4,0,12,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389967
  decide +kernel

theorem step322474 : Forces 13 101 13 [1,8,0,7,4,0,0,6,12,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step228849 : Forces 13 101 12 [1,8,0,7,4,0,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step322470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322471⟩, True.intro⟩, True.intro⟩, step322472⟩, step322473⟩, True.intro⟩, step322474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149983 : Forces 13 101 11 [1,8,0,7,4,0,0,6,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step228849
  decide +kernel

theorem step87870 : Forces 13 101 10 [1,8,0,7,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149979⟩, True.intro⟩, True.intro⟩, step149980⟩, step149981⟩, True.intro⟩, step149982⟩, step149983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42442 : Forces 13 101 9 [1,8,0,7,4,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87870
  decide +kernel

theorem step42443 : Forces 13 101 9 [1,0,8,7,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step42444 : Forces 13 101 9 [1,0,0,7,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 10005 [(108,p 0x32c9894192ce612728939069a3082),(860,p 0x32c98941320e61072883906962882),(107,p 0xcaa4a5044739838a1082),(108,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step42445 : Forces 13 101 9 [1,0,0,7,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step42446 : Forces 13 101 9 [1,0,0,7,4,0,0,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42447 : Forces 13 101 9 [1,0,0,7,4,0,0,6,0,8,3,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step19166 : Forces 13 101 8 [1,0,0,7,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42442⟩, step42443⟩, True.intro⟩, True.intro⟩, step42444⟩, step42445⟩, True.intro⟩, step42446⟩, step42447⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
