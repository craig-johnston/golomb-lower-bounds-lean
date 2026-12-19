import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87923 : Forces 13 101 10 [1,7,0,0,4,0,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step150027 : Forces 13 101 11 [1,7,9,0,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step150028 : Forces 13 101 11 [1,7,9,10,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step228939 : Forces 13 101 12 [1,7,9,0,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step228940 : Forces 13 101 12 [1,7,9,11,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step322600 : Forces 13 101 13 [1,7,9,0,4,10,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322601 : Forces 13 101 13 [1,7,9,12,4,10,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step390029 : Forces 13 101 14 [1,7,9,0,4,10,11,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390030 : Forces 13 101 14 [1,7,9,13,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step390031 : Forces 13 101 14 [1,7,9,0,4,10,11,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322602 : Forces 13 101 13 [1,7,9,0,4,10,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322603 : Forces 13 101 13 [1,7,9,0,4,10,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228941 : Forces 13 101 12 [1,7,9,0,4,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322602⟩, True.intro⟩, step322603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228942 : Forces 13 101 12 [1,7,9,0,4,10,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228943 : Forces 13 101 12 [1,7,9,0,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150029 : Forces 13 101 11 [1,7,9,0,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228940⟩, True.intro⟩, True.intro⟩, step228941⟩, step228942⟩, True.intro⟩, step228943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228944 : Forces 13 101 12 [1,7,9,0,4,0,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228945 : Forces 13 101 12 [1,7,9,11,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step322604 : Forces 13 101 13 [1,7,9,0,4,11,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322605 : Forces 13 101 13 [1,7,9,12,4,11,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step390032 : Forces 13 101 14 [1,7,9,0,4,11,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390033 : Forces 13 101 14 [1,7,9,13,4,11,10,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step390034 : Forces 13 101 14 [1,7,9,0,4,11,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322606 : Forces 13 101 13 [1,7,9,0,4,11,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322607 : Forces 13 101 13 [1,7,9,0,4,11,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228946 : Forces 13 101 12 [1,7,9,0,4,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322606⟩, True.intro⟩, step322607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228947 : Forces 13 101 12 [1,7,9,0,4,0,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228948 : Forces 13 101 12 [1,7,9,0,4,0,10,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150030 : Forces 13 101 11 [1,7,9,0,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228945⟩, True.intro⟩, step228946⟩, True.intro⟩, step228947⟩, True.intro⟩, step228948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150031 : Forces 13 101 11 [1,7,9,0,4,0,0,10,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150032 : Forces 13 101 11 [1,7,9,0,4,0,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87924 : Forces 13 101 10 [1,7,9,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150028⟩, True.intro⟩, step150029⟩, step150030⟩, step150031⟩, True.intro⟩, step150032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150033 : Forces 13 101 11 [1,7,0,9,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step150034 : Forces 13 101 11 [1,7,10,9,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step228949 : Forces 13 101 12 [1,7,0,9,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step228950 : Forces 13 101 12 [1,7,11,9,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step322608 : Forces 13 101 13 [1,7,0,9,4,10,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322609 : Forces 13 101 13 [1,7,12,9,4,10,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step322610 : Forces 13 101 13 [1,7,0,9,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step322611 : Forces 13 101 13 [1,7,0,9,4,10,11,0,6,12,3,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step228951 : Forces 13 101 12 [1,7,0,9,4,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322610⟩, True.intro⟩, step322611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322612 : Forces 13 101 13 [1,7,0,9,4,10,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322613 : Forces 13 101 13 [1,7,12,9,4,10,0,11,6,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520990730839439c8)] ?_
  decide +kernel

theorem step322614 : Forces 13 101 13 [1,7,0,9,4,10,12,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step322615 : Forces 13 101 13 [1,7,0,9,4,10,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228952 : Forces 13 101 12 [1,7,0,9,4,10,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322614⟩, True.intro⟩, True.intro⟩, step322615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228953 : Forces 13 101 12 [1,7,0,9,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150035 : Forces 13 101 11 [1,7,0,9,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228951⟩, step228952⟩, True.intro⟩, step228953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228954 : Forces 13 101 12 [1,7,0,9,4,0,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step228955 : Forces 13 101 12 [1,7,11,9,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step322616 : Forces 13 101 13 [1,7,0,9,4,11,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322617 : Forces 13 101 13 [1,7,12,9,4,11,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step425952 : Forces 13 101 15 [1,7,0,9,4,11,10,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425953 : Forces 13 101 15 [1,7,14,9,4,11,10,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425954 : Forces 13 101 15 [1,7,0,9,4,11,10,12,6,14,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step390035 : Forces 13 101 14 [1,7,0,9,4,11,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322618 : Forces 13 101 13 [1,7,0,9,4,11,10,12,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step390035
  decide +kernel

theorem step322619 : Forces 13 101 13 [1,7,0,9,4,11,10,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228956 : Forces 13 101 12 [1,7,0,9,4,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322618⟩, True.intro⟩, step322619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322620 : Forces 13 101 13 [1,7,0,9,4,0,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322621 : Forces 13 101 13 [1,7,12,9,4,0,10,11,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step425955 : Forces 13 101 15 [1,7,0,9,4,12,10,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425956 : Forces 13 101 15 [1,7,14,9,4,12,10,11,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step425957 : Forces 13 101 15 [1,7,0,9,4,12,10,11,6,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step390036 : Forces 13 101 14 [1,7,0,9,4,12,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step425955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322622 : Forces 13 101 13 [1,7,0,9,4,12,10,11,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step390036
  decide +kernel

theorem step322623 : Forces 13 101 13 [1,7,0,9,4,0,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228957 : Forces 13 101 12 [1,7,0,9,4,0,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322621⟩, True.intro⟩, True.intro⟩, step322622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322624 : Forces 13 101 13 [1,7,0,9,4,0,10,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322625 : Forces 13 101 13 [1,7,12,9,4,0,10,0,6,11,3,2] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step322626 : Forces 13 101 13 [1,7,0,9,4,12,10,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322627 : Forces 13 101 13 [1,7,0,9,4,0,10,12,6,11,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step228958 : Forces 13 101 12 [1,7,0,9,4,0,10,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step322624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322625⟩, True.intro⟩, True.intro⟩, step322626⟩, True.intro⟩, step322627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150036 : Forces 13 101 11 [1,7,0,9,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228955⟩, True.intro⟩, True.intro⟩, step228956⟩, True.intro⟩, step228957⟩, True.intro⟩, step228958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228959 : Forces 13 101 12 [1,7,0,9,4,0,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step322628 : Forces 13 101 13 [1,7,11,9,4,0,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step322629 : Forces 13 101 13 [1,7,11,9,4,12,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322630 : Forces 13 101 13 [1,7,11,9,4,0,12,10,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step322631 : Forces 13 101 13 [1,7,11,9,4,0,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step228960 : Forces 13 101 12 [1,7,11,9,4,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322629⟩, step322630⟩, True.intro⟩, True.intro⟩, step322631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322632 : Forces 13 101 13 [1,7,0,9,4,11,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322633 : Forces 13 101 13 [1,7,12,9,4,11,0,10,6,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520990730839439c8)] ?_
  decide +kernel

theorem step425958 : Forces 13 101 15 [1,7,0,9,4,11,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425959 : Forces 13 101 15 [1,7,14,9,4,11,12,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425960 : Forces 13 101 15 [1,7,0,9,4,11,12,10,6,14,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step390037 : Forces 13 101 14 [1,7,0,9,4,11,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322634 : Forces 13 101 13 [1,7,0,9,4,11,12,10,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step390037
  decide +kernel

theorem step322635 : Forces 13 101 13 [1,7,0,9,4,11,0,10,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228961 : Forces 13 101 12 [1,7,0,9,4,11,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322634⟩, True.intro⟩, True.intro⟩, step322635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322636 : Forces 13 101 13 [1,7,0,9,4,0,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322637 : Forces 13 101 13 [1,7,12,9,4,0,11,10,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step322638 : Forces 13 101 13 [1,7,0,9,4,12,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322639 : Forces 13 101 13 [1,7,0,9,4,0,11,10,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step228962 : Forces 13 101 12 [1,7,0,9,4,0,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322637⟩, True.intro⟩, True.intro⟩, step322638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228963 : Forces 13 101 12 [1,7,0,9,4,0,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150037 : Forces 13 101 11 [1,7,0,9,4,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step228959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228960⟩, True.intro⟩, True.intro⟩, step228961⟩, step228962⟩, True.intro⟩, True.intro⟩, step228963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150038 : Forces 13 101 11 [1,7,0,9,4,0,0,0,6,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87925 : Forces 13 101 10 [1,7,0,9,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150034⟩, True.intro⟩, True.intro⟩, step150035⟩, step150036⟩, step150037⟩, True.intro⟩, step150038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150039 : Forces 13 101 11 [1,7,0,0,4,9,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step228964 : Forces 13 101 12 [1,7,10,0,4,9,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step228965 : Forces 13 101 12 [1,7,10,11,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step322640 : Forces 13 101 13 [1,7,10,0,4,9,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322641 : Forces 13 101 13 [1,7,10,12,4,9,11,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step322642 : Forces 13 101 13 [1,7,10,0,4,9,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322643 : Forces 13 101 13 [1,7,10,0,4,9,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228966 : Forces 13 101 12 [1,7,10,0,4,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322642⟩, True.intro⟩, step322643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228967 : Forces 13 101 12 [1,7,10,0,4,9,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step228968 : Forces 13 101 12 [1,7,10,0,4,9,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150040 : Forces 13 101 11 [1,7,10,0,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228965⟩, True.intro⟩, True.intro⟩, step228966⟩, step228967⟩, True.intro⟩, step228968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228969 : Forces 13 101 12 [1,7,0,10,4,9,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step228970 : Forces 13 101 12 [1,7,11,10,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step322644 : Forces 13 101 13 [1,7,0,10,4,9,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322645 : Forces 13 101 13 [1,7,12,10,4,9,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step322646 : Forces 13 101 13 [1,7,0,10,4,9,11,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step322647 : Forces 13 101 13 [1,7,0,10,4,9,11,0,6,12,3,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step228971 : Forces 13 101 12 [1,7,0,10,4,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322646⟩, True.intro⟩, step322647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322648 : Forces 13 101 13 [1,7,0,10,4,9,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322649 : Forces 13 101 13 [1,7,12,10,4,9,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step322650 : Forces 13 101 13 [1,7,0,10,4,9,12,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step322651 : Forces 13 101 13 [1,7,0,10,4,9,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228972 : Forces 13 101 12 [1,7,0,10,4,9,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322650⟩, True.intro⟩, True.intro⟩, step322651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228973 : Forces 13 101 12 [1,7,0,10,4,9,0,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150041 : Forces 13 101 11 [1,7,0,10,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228971⟩, step228972⟩, True.intro⟩, step228973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228974 : Forces 13 101 12 [1,7,0,0,4,9,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step228975 : Forces 13 101 12 [1,7,11,0,4,9,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step322652 : Forces 13 101 13 [1,7,0,11,4,9,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322653 : Forces 13 101 13 [1,7,12,11,4,9,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step425961 : Forces 13 101 15 [1,7,0,11,4,9,10,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425962 : Forces 13 101 15 [1,7,14,11,4,9,10,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425963 : Forces 13 101 15 [1,7,0,11,4,9,10,12,6,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step390038 : Forces 13 101 14 [1,7,0,11,4,9,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322654 : Forces 13 101 13 [1,7,0,11,4,9,10,12,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390038
  decide +kernel

theorem step322655 : Forces 13 101 13 [1,7,0,11,4,9,10,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228976 : Forces 13 101 12 [1,7,0,11,4,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322654⟩, True.intro⟩, step322655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322656 : Forces 13 101 13 [1,7,0,0,4,9,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322657 : Forces 13 101 13 [1,7,12,0,4,9,10,11,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step425964 : Forces 13 101 15 [1,7,0,12,4,9,10,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425965 : Forces 13 101 15 [1,7,14,12,4,9,10,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step425966 : Forces 13 101 15 [1,7,0,12,4,9,10,11,6,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step390039 : Forces 13 101 14 [1,7,0,12,4,9,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step425964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322658 : Forces 13 101 13 [1,7,0,12,4,9,10,11,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390039
  decide +kernel

theorem step322659 : Forces 13 101 13 [1,7,0,0,4,9,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228977 : Forces 13 101 12 [1,7,0,0,4,9,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322657⟩, step322658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228978 : Forces 13 101 12 [1,7,0,0,4,9,10,0,6,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step150042 : Forces 13 101 11 [1,7,0,0,4,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228975⟩, step228976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228977⟩, True.intro⟩, step228978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228979 : Forces 13 101 12 [1,7,0,0,4,9,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step322660 : Forces 13 101 13 [1,7,11,0,4,9,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322661 : Forces 13 101 13 [1,7,11,12,4,9,0,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step425967 : Forces 13 101 15 [1,7,11,0,4,9,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425968 : Forces 13 101 15 [1,7,11,14,4,9,12,10,6,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step425969 : Forces 13 101 15 [1,7,11,0,4,9,12,10,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390040 : Forces 13 101 14 [1,7,11,0,4,9,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322662 : Forces 13 101 13 [1,7,11,0,4,9,12,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390040
  decide +kernel

theorem step322663 : Forces 13 101 13 [1,7,11,0,4,9,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step228980 : Forces 13 101 12 [1,7,11,0,4,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322661⟩, True.intro⟩, True.intro⟩, step322662⟩, True.intro⟩, True.intro⟩, step322663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322664 : Forces 13 101 13 [1,7,0,11,4,9,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322665 : Forces 13 101 13 [1,7,12,11,4,9,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step425970 : Forces 13 101 15 [1,7,0,11,4,9,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425971 : Forces 13 101 15 [1,7,14,11,4,9,12,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425972 : Forces 13 101 15 [1,7,0,11,4,9,12,10,6,14,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step390041 : Forces 13 101 14 [1,7,0,11,4,9,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322666 : Forces 13 101 13 [1,7,0,11,4,9,12,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390041
  decide +kernel

theorem step322667 : Forces 13 101 13 [1,7,0,11,4,9,0,10,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228981 : Forces 13 101 12 [1,7,0,11,4,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322666⟩, True.intro⟩, True.intro⟩, step322667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322668 : Forces 13 101 13 [1,7,0,0,4,9,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322669 : Forces 13 101 13 [1,7,12,0,4,9,11,10,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step322670 : Forces 13 101 13 [1,7,0,12,4,9,11,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322671 : Forces 13 101 13 [1,7,0,0,4,9,11,10,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step228982 : Forces 13 101 12 [1,7,0,0,4,9,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322669⟩, step322670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228983 : Forces 13 101 12 [1,7,0,0,4,9,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150043 : Forces 13 101 11 [1,7,0,0,4,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step228979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228980⟩, step228981⟩, True.intro⟩, True.intro⟩, step228982⟩, True.intro⟩, True.intro⟩, step228983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150044 : Forces 13 101 11 [1,7,0,0,4,9,0,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87926 : Forces 13 101 10 [1,7,0,0,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150040⟩, step150041⟩, True.intro⟩, True.intro⟩, step150042⟩, step150043⟩, True.intro⟩, step150044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150045 : Forces 13 101 11 [1,7,0,0,4,0,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228984 : Forces 13 101 12 [1,7,10,0,4,0,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step322672 : Forces 13 101 13 [1,7,10,11,4,0,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322673 : Forces 13 101 13 [1,7,10,11,4,12,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step322674 : Forces 13 101 13 [1,7,10,11,4,0,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322675 : Forces 13 101 13 [1,7,10,11,4,0,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228985 : Forces 13 101 12 [1,7,10,11,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322673⟩, True.intro⟩, step322674⟩, True.intro⟩, step322675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322676 : Forces 13 101 13 [1,7,10,0,4,11,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390042 : Forces 13 101 14 [1,7,10,12,4,11,9,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step390043 : Forces 13 101 14 [1,7,10,12,4,11,9,13,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step390044 : Forces 13 101 14 [1,7,10,12,4,11,9,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step322677 : Forces 13 101 13 [1,7,10,12,4,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390043⟩, True.intro⟩, step390044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322678 : Forces 13 101 13 [1,7,10,0,4,11,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322679 : Forces 13 101 13 [1,7,10,0,4,11,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228986 : Forces 13 101 12 [1,7,10,0,4,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322678⟩, True.intro⟩, step322679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228987 : Forces 13 101 12 [1,7,10,0,4,0,9,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step228988 : Forces 13 101 12 [1,7,10,0,4,0,9,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150046 : Forces 13 101 11 [1,7,10,0,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228985⟩, True.intro⟩, step228986⟩, True.intro⟩, step228987⟩, True.intro⟩, step228988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228989 : Forces 13 101 12 [1,7,0,10,4,0,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322680 : Forces 13 101 13 [1,7,11,10,4,0,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322681 : Forces 13 101 13 [1,7,11,10,4,12,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step322682 : Forces 13 101 13 [1,7,11,10,4,0,9,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322683 : Forces 13 101 13 [1,7,11,10,4,0,9,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step228990 : Forces 13 101 12 [1,7,11,10,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322681⟩, True.intro⟩, step322682⟩, True.intro⟩, step322683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322684 : Forces 13 101 13 [1,7,0,10,4,11,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322685 : Forces 13 101 13 [1,7,12,10,4,11,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step390045 : Forces 13 101 14 [1,7,0,10,4,11,9,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390046 : Forces 13 101 14 [1,7,13,10,4,11,9,12,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step390047 : Forces 13 101 14 [1,7,0,10,4,11,9,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322686 : Forces 13 101 13 [1,7,0,10,4,11,9,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322687 : Forces 13 101 13 [1,7,0,10,4,11,9,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228991 : Forces 13 101 12 [1,7,0,10,4,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322686⟩, True.intro⟩, step322687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322688 : Forces 13 101 13 [1,7,0,10,4,0,9,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322689 : Forces 13 101 13 [1,7,12,10,4,0,9,11,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step322690 : Forces 13 101 13 [1,7,0,10,4,12,9,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322691 : Forces 13 101 13 [1,7,0,10,4,0,9,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228992 : Forces 13 101 12 [1,7,0,10,4,0,9,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322689⟩, True.intro⟩, True.intro⟩, step322690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228993 : Forces 13 101 12 [1,7,0,10,4,0,9,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150047 : Forces 13 101 11 [1,7,0,10,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228990⟩, True.intro⟩, True.intro⟩, step228991⟩, True.intro⟩, step228992⟩, True.intro⟩, step228993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228994 : Forces 13 101 12 [1,7,0,0,4,10,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step228995 : Forces 13 101 12 [1,7,11,0,4,10,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step322692 : Forces 13 101 13 [1,7,0,11,4,10,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322693 : Forces 13 101 13 [1,7,12,11,4,10,9,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step390048 : Forces 13 101 14 [1,7,0,11,4,10,9,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390049 : Forces 13 101 14 [1,7,13,11,4,10,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step390050 : Forces 13 101 14 [1,7,0,11,4,10,9,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322694 : Forces 13 101 13 [1,7,0,11,4,10,9,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322695 : Forces 13 101 13 [1,7,0,11,4,10,9,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228996 : Forces 13 101 12 [1,7,0,11,4,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322694⟩, True.intro⟩, step322695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322696 : Forces 13 101 13 [1,7,0,0,4,10,9,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322697 : Forces 13 101 13 [1,7,12,0,4,10,9,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step322698 : Forces 13 101 13 [1,7,0,12,4,10,9,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322699 : Forces 13 101 13 [1,7,0,0,4,10,9,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228997 : Forces 13 101 12 [1,7,0,0,4,10,9,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322697⟩, step322698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228998 : Forces 13 101 12 [1,7,0,0,4,10,9,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150048 : Forces 13 101 11 [1,7,0,0,4,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step228994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228995⟩, step228996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228997⟩, True.intro⟩, step228998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228999 : Forces 13 101 12 [1,7,0,0,4,0,9,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step229000 : Forces 13 101 12 [1,7,11,0,4,0,9,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step322700 : Forces 13 101 13 [1,7,0,11,4,0,9,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322701 : Forces 13 101 13 [1,7,12,11,4,0,9,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step322702 : Forces 13 101 13 [1,7,0,11,4,12,9,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322703 : Forces 13 101 13 [1,7,0,11,4,0,9,10,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229001 : Forces 13 101 12 [1,7,0,11,4,0,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322701⟩, True.intro⟩, True.intro⟩, step322702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322704 : Forces 13 101 13 [1,7,0,0,4,11,9,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322705 : Forces 13 101 13 [1,7,12,0,4,11,9,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step322706 : Forces 13 101 13 [1,7,0,12,4,11,9,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322707 : Forces 13 101 13 [1,7,0,0,4,11,9,10,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229002 : Forces 13 101 12 [1,7,0,0,4,11,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322705⟩, step322706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229003 : Forces 13 101 12 [1,7,0,0,4,0,9,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150049 : Forces 13 101 11 [1,7,0,0,4,0,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step228999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229000⟩, step229001⟩, True.intro⟩, step229002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150050 : Forces 13 101 11 [1,7,0,0,4,0,9,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step87927 : Forces 13 101 10 [1,7,0,0,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150046⟩, step150047⟩, True.intro⟩, step150048⟩, True.intro⟩, step150049⟩, True.intro⟩, step150050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150051 : Forces 13 101 11 [1,7,0,0,4,0,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step229004 : Forces 13 101 12 [1,7,10,0,4,0,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step229005 : Forces 13 101 12 [1,7,10,11,4,0,0,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step229006 : Forces 13 101 12 [1,7,10,0,4,11,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step322708 : Forces 13 101 13 [1,7,10,0,4,0,11,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322709 : Forces 13 101 13 [1,7,10,12,4,0,11,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step390051 : Forces 13 101 14 [1,7,10,0,4,12,11,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390052 : Forces 13 101 14 [1,7,10,13,4,12,11,9,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step390053 : Forces 13 101 14 [1,7,10,0,4,12,11,9,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step322710 : Forces 13 101 13 [1,7,10,0,4,12,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step390051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322711 : Forces 13 101 13 [1,7,10,0,4,0,11,9,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229007 : Forces 13 101 12 [1,7,10,0,4,0,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step322708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322709⟩, True.intro⟩, step322710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229008 : Forces 13 101 12 [1,7,10,0,4,0,0,9,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150052 : Forces 13 101 11 [1,7,10,0,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step229004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229005⟩, True.intro⟩, step229006⟩, step229007⟩, True.intro⟩, True.intro⟩, step229008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229009 : Forces 13 101 12 [1,7,0,10,4,0,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step322712 : Forces 13 101 13 [1,7,11,10,4,0,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step322713 : Forces 13 101 13 [1,7,11,10,4,12,0,9,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step322714 : Forces 13 101 13 [1,7,11,10,4,0,12,9,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step322715 : Forces 13 101 13 [1,7,11,10,4,0,0,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step229010 : Forces 13 101 12 [1,7,11,10,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step322712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322713⟩, step322714⟩, True.intro⟩, True.intro⟩, step322715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229011 : Forces 13 101 12 [1,7,0,10,4,11,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step322716 : Forces 13 101 13 [1,7,0,10,4,0,11,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322717 : Forces 13 101 13 [1,7,12,10,4,0,11,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step322718 : Forces 13 101 13 [1,7,0,10,4,12,11,9,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322719 : Forces 13 101 13 [1,7,0,10,4,0,11,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step229012 : Forces 13 101 12 [1,7,0,10,4,0,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step322716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322717⟩, True.intro⟩, True.intro⟩, step322718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229013 : Forces 13 101 12 [1,7,0,10,4,0,0,9,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150053 : Forces 13 101 11 [1,7,0,10,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step229009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229010⟩, True.intro⟩, True.intro⟩, step229011⟩, step229012⟩, True.intro⟩, True.intro⟩, step229013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229014 : Forces 13 101 12 [1,7,0,0,4,10,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step322720 : Forces 13 101 13 [1,7,11,0,4,10,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390054 : Forces 13 101 14 [1,7,11,12,4,10,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390055 : Forces 13 101 14 [1,7,11,12,4,10,13,9,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step390056 : Forces 13 101 14 [1,7,11,12,4,10,0,9,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step322721 : Forces 13 101 13 [1,7,11,12,4,10,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step390054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390055⟩, True.intro⟩, True.intro⟩, step390056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390057 : Forces 13 101 14 [1,7,11,0,4,10,12,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390058 : Forces 13 101 14 [1,7,11,13,4,10,12,9,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step390059 : Forces 13 101 14 [1,7,11,0,4,10,12,9,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step322722 : Forces 13 101 13 [1,7,11,0,4,10,12,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step390057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322723 : Forces 13 101 13 [1,7,11,0,4,10,0,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step229015 : Forces 13 101 12 [1,7,11,0,4,10,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step322720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322721⟩, True.intro⟩, True.intro⟩, step322722⟩, True.intro⟩, True.intro⟩, step322723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229016 : Forces 13 101 12 [1,7,0,11,4,10,0,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step322724 : Forces 13 101 13 [1,7,0,0,4,10,11,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322725 : Forces 13 101 13 [1,7,12,0,4,10,11,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step322726 : Forces 13 101 13 [1,7,0,12,4,10,11,9,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322727 : Forces 13 101 13 [1,7,0,0,4,10,11,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step229017 : Forces 13 101 12 [1,7,0,0,4,10,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step322724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322725⟩, step322726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229018 : Forces 13 101 12 [1,7,0,0,4,10,0,9,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150054 : Forces 13 101 11 [1,7,0,0,4,10,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step229014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229015⟩, step229016⟩, True.intro⟩, True.intro⟩, step229017⟩, True.intro⟩, True.intro⟩, step229018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229019 : Forces 13 101 12 [1,7,0,0,4,0,10,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step229020 : Forces 13 101 12 [1,7,11,0,4,0,10,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step229021 : Forces 13 101 12 [1,7,0,11,4,0,10,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step229022 : Forces 13 101 12 [1,7,0,0,4,11,10,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step229023 : Forces 13 101 12 [1,7,0,0,4,0,10,9,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step150055 : Forces 13 101 11 [1,7,0,0,4,0,10,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step229019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229020⟩, step229021⟩, True.intro⟩, step229022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150056 : Forces 13 101 11 [1,7,0,0,4,0,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87928 : Forces 13 101 10 [1,7,0,0,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150052⟩, step150053⟩, True.intro⟩, step150054⟩, step150055⟩, True.intro⟩, True.intro⟩, step150056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87929 : Forces 13 101 10 [1,7,0,0,4,0,0,0,6,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step42476 : Forces 13 101 9 [1,7,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87924⟩, step87925⟩, True.intro⟩, step87926⟩, step87927⟩, step87928⟩, True.intro⟩, step87929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19172 : Forces 13 101 8 [1,7,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42476
  decide +kernel

end Pure13L101
