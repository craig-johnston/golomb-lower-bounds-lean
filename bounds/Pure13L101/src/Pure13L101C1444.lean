import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3217 : Forces 13 101 6 [1,0,0,0,0,4,0,0,3,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939889e5962882),(1,p 0x32c98a4934c839879a4922082),(1,p 0xc98a51344739869638e1882)] ?_
  decide +kernel

theorem step18201 : Forces 13 101 8 [1,5,0,0,0,4,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40325 : Forces 13 101 9 [1,5,7,0,0,4,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step40326 : Forces 13 101 9 [1,5,7,8,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step40327 : Forces 13 101 9 [1,5,7,0,8,4,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step40328 : Forces 13 101 9 [1,5,7,0,0,4,8,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step83817 : Forces 13 101 10 [1,5,7,0,0,4,0,8,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step83818 : Forces 13 101 10 [1,5,7,9,0,4,0,8,3,0,0,2] [] Required := by
  refine priced 10004 [(390,p 0x32c98a48c520a9473131ca40c51862883142),(129,p 0xcb2629231482649cc3c62902946),(520,p 0xcb2629229482649cc3c62902946),(130,p 0xcb2629229482649cc3462902946)] ?_
  decide +kernel

theorem step83819 : Forces 13 101 10 [1,5,7,0,9,4,0,8,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step83820 : Forces 13 101 10 [1,5,7,0,0,4,9,8,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step83821 : Forces 13 101 10 [1,5,7,0,0,4,0,8,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step83822 : Forces 13 101 10 [1,5,7,0,0,4,0,8,3,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step40329 : Forces 13 101 9 [1,5,7,0,0,4,0,8,3,0,0,2] [] Required := by
  refine splitGap ?_ step83817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83818⟩, step83819⟩, True.intro⟩, step83820⟩, True.intro⟩, True.intro⟩, step83821⟩, step83822⟩, True.intro⟩
  decide +kernel

theorem step40330 : Forces 13 101 9 [1,5,7,0,0,4,0,0,3,8,0,2] [] Required := by
  refine priced 9999 [(289,p 0x64c5a862d265528e62678c41862083102),(166,p 0x64c5a862d255320e61e68a41842082102),(578,p 0x64c5a862d255320e61e68841842082102),(165,p 0x64c5a862d25531ce61e68841842082102),(331,p 0x64c5a85ad24cf1ce61a2108),(289,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step83823 : Forces 13 101 10 [1,5,7,0,0,4,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step83824 : Forces 13 101 10 [1,5,7,9,0,4,0,0,3,0,8,2] [] Required := by
  refine priced 10003 [(476,p 0x1931492a992730f18a40c51852882942),(953,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step83825 : Forces 13 101 10 [1,5,7,0,9,4,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step83826 : Forces 13 101 10 [1,5,7,0,0,4,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step83827 : Forces 13 101 10 [1,5,7,0,0,4,0,9,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83828 : Forces 13 101 10 [1,5,7,0,0,4,0,0,3,9,8,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step40331 : Forces 13 101 9 [1,5,7,0,0,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83824⟩, step83825⟩, True.intro⟩, step83826⟩, step83827⟩, True.intro⟩, step83828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18202 : Forces 13 101 8 [1,5,7,0,0,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40326⟩, step40327⟩, True.intro⟩, step40328⟩, step40329⟩, True.intro⟩, step40330⟩, step40331⟩, True.intro⟩
  decide +kernel

theorem step40332 : Forces 13 101 9 [1,5,0,7,0,4,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step40333 : Forces 13 101 9 [1,5,8,7,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step40334 : Forces 13 101 9 [1,5,0,7,8,4,0,0,3,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x659314932a94730939439c834618830c2),(286,p 0x65931492a992730739439c82c418820c2),(286,p 0x32c98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step40335 : Forces 13 101 9 [1,5,0,7,0,4,8,0,3,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step40336 : Forces 13 101 9 [1,5,0,7,0,4,0,8,3,0,0,2] [] Required := by
  refine priced 10002 [(141,p 0x659314918a41528e626394834618830c2),(211,p 0x659314918a41528e622394834618830c2),(141,p 0x659314918a41528e622394834518828c2),(70,p 0x659314918a41324e61e31482c418820c2),(493,p 0x659314914a41324e61e31482c418820c2),(71,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step40337 : Forces 13 101 9 [1,5,0,7,0,4,0,0,3,8,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d25531ce61e314824418820c2),(313,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step83829 : Forces 13 101 10 [1,5,0,7,0,4,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83830 : Forces 13 101 10 [1,5,9,7,0,4,0,0,3,0,8,2] [] Required := by
  refine priced 10003 [(476,p 0x1931492a992730f18a40c51852882942),(953,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step223263 : Forces 13 101 12 [1,5,0,7,9,4,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223264 : Forces 13 101 12 [1,5,11,7,9,4,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step316720 : Forces 13 101 13 [1,5,0,7,9,4,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316721 : Forces 13 101 13 [1,5,12,7,9,4,11,0,3,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step316722 : Forces 13 101 13 [1,5,0,7,9,4,11,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316723 : Forces 13 101 13 [1,5,0,7,9,4,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step223265 : Forces 13 101 12 [1,5,0,7,9,4,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316722⟩, True.intro⟩, step316723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223266 : Forces 13 101 12 [1,5,0,7,9,4,0,11,3,0,8,2] [] Required := by
  refine priced 9999 [(727,p 0xc98a48c520a92730939439c834618830c2),(182,p 0xc98a48c520a92730939439c82c418820c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step316724 : Forces 13 101 13 [1,5,0,7,9,4,0,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step316725 : Forces 13 101 13 [1,5,12,7,9,4,0,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step316726 : Forces 13 101 13 [1,5,0,7,9,4,12,0,3,11,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step316727 : Forces 13 101 13 [1,5,0,7,9,4,0,12,3,11,8,2] [] Required := by
  refine priced 12 [(1,p 0xa94730939439c834618830c2)] ?_
  decide +kernel

theorem step223267 : Forces 13 101 12 [1,5,0,7,9,4,0,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step316724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316726⟩, step316727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144796 : Forces 13 101 11 [1,5,0,7,9,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223265⟩, step223266⟩, True.intro⟩, step223267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83831 : Forces 13 101 10 [1,5,0,7,9,4,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144796
  decide +kernel

theorem step83832 : Forces 13 101 10 [1,5,0,7,0,4,9,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step223268 : Forces 13 101 12 [1,5,0,7,0,4,0,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223269 : Forces 13 101 12 [1,5,11,7,0,4,0,9,3,0,8,2] [] Required := by
  refine priced 9999 [(230,p 0xc98a48c520a9473131ca40c51862883142),(115,p 0xc98a48c520992730f18a40c51862883142),(919,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step223270 : Forces 13 101 12 [1,5,0,7,11,4,0,9,3,0,8,2] [] Required := by
  refine priced 10003 [(114,p 0xc98a48c520a94730939439c834618830c2),(454,p 0xc98a48c520a92730939439c834618830c2),(114,p 0xc98a48c520a92730939439c834518828c2),(341,p 0x64c52462904c939839ca24418820c2)] ?_
  decide +kernel

theorem step223271 : Forces 13 101 12 [1,5,0,7,0,4,11,9,3,0,8,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520628e29462649483c618830c2),(4,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step223272 : Forces 13 101 12 [1,5,0,7,0,4,0,9,3,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144797 : Forces 13 101 11 [1,5,0,7,0,4,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step223268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223269⟩, True.intro⟩, step223270⟩, True.intro⟩, step223271⟩, True.intro⟩, True.intro⟩, step223272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83833 : Forces 13 101 10 [1,5,0,7,0,4,0,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144797
  decide +kernel

theorem step83834 : Forces 13 101 10 [1,5,0,7,0,4,0,0,3,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x5d324e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step40338 : Forces 13 101 9 [1,5,0,7,0,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83830⟩, True.intro⟩, step83831⟩, True.intro⟩, step83832⟩, step83833⟩, True.intro⟩, step83834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18203 : Forces 13 101 8 [1,5,0,7,0,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40333⟩, True.intro⟩, step40334⟩, True.intro⟩, step40335⟩, step40336⟩, True.intro⟩, step40337⟩, step40338⟩, True.intro⟩
  decide +kernel

theorem step40339 : Forces 13 101 9 [1,5,0,0,7,4,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step40340 : Forces 13 101 9 [1,5,8,0,7,4,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(167,p 0x659314932a92730939478c41862083102),(333,p 0x65931492e992730839478c41862083102),(167,p 0x65931492678e730739468a41842082102),(2333,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step40341 : Forces 13 101 9 [1,5,0,8,7,4,0,0,3,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x659314932a94730939439c834618830c2),(286,p 0x65931492a992730739439c82c418820c2),(286,p 0x32c98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step83835 : Forces 13 101 10 [1,5,0,0,7,4,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83836 : Forces 13 101 10 [1,5,9,0,7,4,8,0,3,0,0,2] [] Required := by
  refine priced 10000 [(385,p 0x32c98a499290714830941478e41862083102),(384,p 0x32c98a495290712830941478c41852082902),(385,p 0xcaa52924c841c2108),(1923,p 0x325294)] ?_
  decide +kernel

theorem step83837 : Forces 13 101 10 [1,5,0,9,7,4,8,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83838 : Forces 13 101 10 [1,5,0,0,7,4,8,9,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step83839 : Forces 13 101 10 [1,5,0,0,7,4,8,0,3,9,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step83840 : Forces 13 101 10 [1,5,0,0,7,4,8,0,3,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step40342 : Forces 13 101 9 [1,5,0,0,7,4,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83836⟩, step83837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83838⟩, True.intro⟩, step83839⟩, step83840⟩, True.intro⟩
  decide +kernel

theorem step40343 : Forces 13 101 9 [1,5,0,0,7,4,0,8,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step40344 : Forces 13 101 9 [1,5,0,0,7,4,0,0,3,8,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step83841 : Forces 13 101 10 [1,5,0,0,7,4,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step316728 : Forces 13 101 13 [1,5,9,0,7,4,0,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316729 : Forces 13 101 13 [1,5,9,12,7,4,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386247 : Forces 13 101 14 [1,5,9,0,7,4,12,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386248 : Forces 13 101 14 [1,5,9,13,7,4,12,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386249 : Forces 13 101 14 [1,5,9,0,7,4,12,13,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386250 : Forces 13 101 14 [1,5,9,0,7,4,12,0,3,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step316730 : Forces 13 101 13 [1,5,9,0,7,4,12,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386249⟩, True.intro⟩, step386250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316731 : Forces 13 101 13 [1,5,9,0,7,4,0,12,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316732 : Forces 13 101 13 [1,5,9,0,7,4,0,0,3,12,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223273 : Forces 13 101 12 [1,5,9,0,7,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316729⟩, True.intro⟩, True.intro⟩, step316730⟩, step316731⟩, True.intro⟩, step316732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144798 : Forces 13 101 11 [1,5,9,0,7,4,0,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step223273
  decide +kernel

theorem step83842 : Forces 13 101 10 [1,5,9,0,7,4,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144798
  decide +kernel

theorem step316733 : Forces 13 101 13 [1,5,0,9,7,4,0,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step316734 : Forces 13 101 13 [1,5,12,9,7,4,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step316735 : Forces 13 101 13 [1,5,0,9,7,4,12,0,3,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step316736 : Forces 13 101 13 [1,5,0,9,7,4,0,12,3,0,8,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520a92730939439c834618830c2),(535,p 0xc98a48c520a92730939439c834518828c2),(179,p 0xc98a48c520992730939439c834518828c2),(178,p 0x32629229481e39cc24318818c2)] ?_
  decide +kernel

theorem step316737 : Forces 13 101 13 [1,5,0,9,7,4,0,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step223274 : Forces 13 101 12 [1,5,0,9,7,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316735⟩, step316736⟩, True.intro⟩, step316737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144799 : Forces 13 101 11 [1,5,0,9,7,4,0,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step223274
  decide +kernel

theorem step83843 : Forces 13 101 10 [1,5,0,9,7,4,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144799
  decide +kernel

theorem step316738 : Forces 13 101 13 [1,5,0,0,7,4,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step423364 : Forces 13 101 15 [1,5,12,0,7,4,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440712 : Forces 13 101 16 [1,5,12,14,7,4,9,0,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440713 : Forces 13 101 16 [1,5,12,14,7,4,9,15,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step440714 : Forces 13 101 16 [1,5,12,14,7,4,9,0,3,15,8,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step423365 : Forces 13 101 15 [1,5,12,14,7,4,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step440712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440713⟩, True.intro⟩, step440714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423366 : Forces 13 101 15 [1,5,12,0,7,4,9,14,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step423367 : Forces 13 101 15 [1,5,12,0,7,4,9,0,3,14,8,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step386251 : Forces 13 101 14 [1,5,12,0,7,4,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423366⟩, True.intro⟩, step423367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316739 : Forces 13 101 13 [1,5,12,0,7,4,9,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step386251
  decide +kernel

theorem step423368 : Forces 13 101 15 [1,5,0,12,7,4,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step423369 : Forces 13 101 15 [1,5,14,12,7,4,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step423370 : Forces 13 101 15 [1,5,0,12,7,4,9,14,3,0,8,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step440715 : Forces 13 101 16 [1,5,0,12,7,4,9,0,3,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step440716 : Forces 13 101 16 [1,5,15,12,7,4,9,0,3,14,8,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step440717 : Forces 13 101 16 [1,5,0,12,7,4,9,15,3,14,8,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step423371 : Forces 13 101 15 [1,5,0,12,7,4,9,0,3,14,8,2] [] Required := by
  refine splitGap ?_ step440715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386252 : Forces 13 101 14 [1,5,0,12,7,4,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423370⟩, True.intro⟩, step423371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316740 : Forces 13 101 13 [1,5,0,12,7,4,9,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step386252
  decide +kernel

theorem step316741 : Forces 13 101 13 [1,5,0,0,7,4,9,12,3,0,8,2] [] Required := by
  refine priced 40 [(2,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0x19314916a40d24318818c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step316742 : Forces 13 101 13 [1,5,0,0,7,4,9,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223275 : Forces 13 101 12 [1,5,0,0,7,4,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316739⟩, step316740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316741⟩, True.intro⟩, step316742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144800 : Forces 13 101 11 [1,5,0,0,7,4,9,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step223275
  decide +kernel

theorem step83844 : Forces 13 101 10 [1,5,0,0,7,4,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144800
  decide +kernel

theorem step83845 : Forces 13 101 10 [1,5,0,0,7,4,0,9,3,0,8,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a41528e612728f34618830c2),(1,p 0x19314918a41324e612728d2c418820c2),(2,p 0xa52818c6)] ?_
  decide +kernel

theorem step83846 : Forces 13 101 10 [1,5,0,0,7,4,0,0,3,9,8,2] [] Required := by
  refine priced 9999 [(476,p 0x55320e60e728d1c318818c2),(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step40345 : Forces 13 101 9 [1,5,0,0,7,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83842⟩, step83843⟩, True.intro⟩, True.intro⟩, step83844⟩, step83845⟩, True.intro⟩, step83846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18204 : Forces 13 101 8 [1,5,0,0,7,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40340⟩, step40341⟩, True.intro⟩, True.intro⟩, step40342⟩, step40343⟩, True.intro⟩, step40344⟩, step40345⟩, True.intro⟩
  decide +kernel

theorem step40346 : Forces 13 101 9 [1,5,0,0,0,4,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83847 : Forces 13 101 10 [1,5,8,0,0,4,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83848 : Forces 13 101 10 [1,5,8,9,0,4,7,0,3,0,0,2] [] Required := by
  refine priced 6 [(1,p 0xcb262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step83849 : Forces 13 101 10 [1,5,8,0,9,4,7,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83850 : Forces 13 101 10 [1,5,8,0,0,4,7,9,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x65529491a2108)] ?_
  decide +kernel

theorem step83851 : Forces 13 101 10 [1,5,8,0,0,4,7,0,3,9,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x3262d431692a4a0e25061e68a41842082102),(334,p 0x62d625081a2108),(333,p 0x316b1a2108),(333,p 0xc5ac314a)] ?_
  decide +kernel

theorem step83852 : Forces 13 101 10 [1,5,8,0,0,4,7,0,3,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step40347 : Forces 13 101 9 [1,5,8,0,0,4,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83848⟩, step83849⟩, True.intro⟩, True.intro⟩, step83850⟩, True.intro⟩, step83851⟩, step83852⟩, True.intro⟩
  decide +kernel

theorem step40348 : Forces 13 101 9 [1,5,0,8,0,4,7,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83853 : Forces 13 101 10 [1,5,0,0,8,4,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83854 : Forces 13 101 10 [1,5,9,0,8,4,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(385,p 0x32c98a499290714830941478e41862083102),(384,p 0x32c98a495290712830941478c41852082902),(385,p 0xcaa52924c841c2108),(1923,p 0x325294)] ?_
  decide +kernel

theorem step83855 : Forces 13 101 10 [1,5,0,9,8,4,7,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83856 : Forces 13 101 10 [1,5,0,0,8,4,7,9,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83857 : Forces 13 101 10 [1,5,0,0,8,4,7,0,3,9,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step83858 : Forces 13 101 10 [1,5,0,0,8,4,7,0,3,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step40349 : Forces 13 101 9 [1,5,0,0,8,4,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83854⟩, step83855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83856⟩, True.intro⟩, step83857⟩, step83858⟩, True.intro⟩
  decide +kernel

theorem step40350 : Forces 13 101 9 [1,5,0,0,0,4,7,8,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step40351 : Forces 13 101 9 [1,5,0,0,0,4,7,0,3,8,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step83859 : Forces 13 101 10 [1,5,0,0,0,4,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step316743 : Forces 13 101 13 [1,5,9,0,0,4,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316744 : Forces 13 101 13 [1,5,9,12,0,4,7,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step386253 : Forces 13 101 14 [1,5,9,0,12,4,7,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step450170 : Forces 13 101 18 [1,5,9,13,12,4,7,0,3,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step450171 : Forces 13 101 18 [1,5,9,13,12,4,7,17,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step450172 : Forces 13 101 18 [1,5,9,13,12,4,7,0,3,17,8,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step447970 : Forces 13 101 17 [1,5,9,13,12,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step450170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450171⟩, True.intro⟩, step450172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440718 : Forces 13 101 16 [1,5,9,13,12,4,7,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step447970
  decide +kernel

theorem step423372 : Forces 13 101 15 [1,5,9,13,12,4,7,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step440718
  decide +kernel

theorem step386254 : Forces 13 101 14 [1,5,9,13,12,4,7,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step423372
  decide +kernel

theorem step386255 : Forces 13 101 14 [1,5,9,0,12,4,7,13,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386256 : Forces 13 101 14 [1,5,9,0,12,4,7,0,3,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step316745 : Forces 13 101 13 [1,5,9,0,12,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386255⟩, True.intro⟩, step386256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316746 : Forces 13 101 13 [1,5,9,0,0,4,7,12,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316747 : Forces 13 101 13 [1,5,9,0,0,4,7,0,3,12,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223276 : Forces 13 101 12 [1,5,9,0,0,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316744⟩, step316745⟩, True.intro⟩, True.intro⟩, step316746⟩, True.intro⟩, step316747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144801 : Forces 13 101 11 [1,5,9,0,0,4,7,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step223276
  decide +kernel

theorem step83860 : Forces 13 101 10 [1,5,9,0,0,4,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144801
  decide +kernel

theorem step83861 : Forces 13 101 10 [1,5,0,9,0,4,7,0,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step316748 : Forces 13 101 13 [1,5,0,0,9,4,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step423373 : Forces 13 101 15 [1,5,12,0,9,4,7,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440719 : Forces 13 101 16 [1,5,12,14,9,4,7,0,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440720 : Forces 13 101 16 [1,5,12,14,9,4,7,15,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step440721 : Forces 13 101 16 [1,5,12,14,9,4,7,0,3,15,8,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step423374 : Forces 13 101 15 [1,5,12,14,9,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step440719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440720⟩, True.intro⟩, step440721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423375 : Forces 13 101 15 [1,5,12,0,9,4,7,14,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step423376 : Forces 13 101 15 [1,5,12,0,9,4,7,0,3,14,8,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step386257 : Forces 13 101 14 [1,5,12,0,9,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423375⟩, True.intro⟩, step423376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316749 : Forces 13 101 13 [1,5,12,0,9,4,7,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step386257
  decide +kernel

theorem step423377 : Forces 13 101 15 [1,5,0,12,9,4,7,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step423378 : Forces 13 101 15 [1,5,14,12,9,4,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step423379 : Forces 13 101 15 [1,5,0,12,9,4,7,14,3,0,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423380 : Forces 13 101 15 [1,5,0,12,9,4,7,0,3,14,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step386258 : Forces 13 101 14 [1,5,0,12,9,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423379⟩, True.intro⟩, step423380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316750 : Forces 13 101 13 [1,5,0,12,9,4,7,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step386258
  decide +kernel

theorem step316751 : Forces 13 101 13 [1,5,0,0,9,4,7,12,3,0,8,2] [] Required := by
  refine priced 40 [(2,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0x19314916a40d24318818c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step316752 : Forces 13 101 13 [1,5,0,0,9,4,7,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223277 : Forces 13 101 12 [1,5,0,0,9,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316749⟩, step316750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316751⟩, True.intro⟩, step316752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144802 : Forces 13 101 11 [1,5,0,0,9,4,7,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step223277
  decide +kernel

theorem step83862 : Forces 13 101 10 [1,5,0,0,9,4,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144802
  decide +kernel

theorem step83863 : Forces 13 101 10 [1,5,0,0,0,4,7,9,3,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step83864 : Forces 13 101 10 [1,5,0,0,0,4,7,0,3,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x54941c4a0c3cd24418820c2),(555,p 0x4c941c420c3cd24418820c2),(1111,p 0x26420e34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step40352 : Forces 13 101 9 [1,5,0,0,0,4,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83860⟩, step83861⟩, step83862⟩, True.intro⟩, True.intro⟩, step83863⟩, True.intro⟩, step83864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18205 : Forces 13 101 8 [1,5,0,0,0,4,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40347⟩, step40348⟩, step40349⟩, True.intro⟩, True.intro⟩, step40350⟩, True.intro⟩, step40351⟩, step40352⟩, True.intro⟩
  decide +kernel

theorem step40353 : Forces 13 101 9 [1,5,0,0,0,4,0,7,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step83865 : Forces 13 101 10 [1,5,8,0,0,4,0,7,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step83866 : Forces 13 101 10 [1,5,8,9,0,4,0,7,3,0,0,2] [] Required := by
  refine priced 10004 [(390,p 0x32c98a48c520a9473131ca40c51862883142),(129,p 0xcb2629231482649cc3c62902946),(520,p 0xcb2629229482649cc3c62902946),(130,p 0xcb2629229482649cc3462902946)] ?_
  decide +kernel

theorem step83867 : Forces 13 101 10 [1,5,8,0,9,4,0,7,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83868 : Forces 13 101 10 [1,5,8,0,0,4,9,7,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83869 : Forces 13 101 10 [1,5,8,0,0,4,0,7,3,9,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step316753 : Forces 13 101 13 [1,5,8,0,0,4,0,7,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step316754 : Forces 13 101 13 [1,5,8,12,0,4,0,7,3,0,9,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520a9473131ca40c51862883142),(1,p 0x64c52462904c939888c520628c2944),(3,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step316755 : Forces 13 101 13 [1,5,8,0,12,4,0,7,3,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730939468c41852082902)] ?_
  decide +kernel

theorem step316756 : Forces 13 101 13 [1,5,8,0,0,4,12,7,3,0,9,2] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68841842082102),(3,p 0x162108)] ?_
  decide +kernel

theorem step316757 : Forces 13 101 13 [1,5,8,0,0,4,0,7,3,12,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step223278 : Forces 13 101 12 [1,5,8,0,0,4,0,7,3,0,9,2] [] Required := by
  refine splitGap ?_ step316753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316754⟩, step316755⟩, True.intro⟩, step316756⟩, True.intro⟩, True.intro⟩, step316757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144803 : Forces 13 101 11 [1,5,8,0,0,4,0,7,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step223278
  decide +kernel

theorem step83870 : Forces 13 101 10 [1,5,8,0,0,4,0,7,3,0,9,2] [] Required := by
  refine advance 7 9 ?_ step144803
  decide +kernel

theorem step40354 : Forces 13 101 9 [1,5,8,0,0,4,0,7,3,0,0,2] [] Required := by
  refine splitGap ?_ step83865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83866⟩, step83867⟩, True.intro⟩, step83868⟩, True.intro⟩, True.intro⟩, step83869⟩, step83870⟩, True.intro⟩
  decide +kernel

theorem step40355 : Forces 13 101 9 [1,5,0,8,0,4,0,7,3,0,0,2] [] Required := by
  refine priced 10002 [(141,p 0x659314918a41528e626394834618830c2),(211,p 0x659314918a41528e622394834618830c2),(141,p 0x659314918a41528e622394834518828c2),(70,p 0x659314918a41324e61e31482c418820c2),(493,p 0x659314914a41324e61e31482c418820c2),(71,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step40356 : Forces 13 101 9 [1,5,0,0,8,4,0,7,3,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x659314918a41524e612728f34618830c2),(694,p 0x659314918a41524e612728d2c518828c2),(139,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step40357 : Forces 13 101 9 [1,5,0,0,0,4,8,7,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x659314918a40c51c5a8c4d334618830c2),(416,p 0x1964c52452903cd24418820c2),(625,p 0xcaa529234924318818c2)] ?_
  decide +kernel

theorem step40358 : Forces 13 101 9 [1,5,0,0,0,4,0,7,3,8,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step40359 : Forces 13 101 9 [1,5,0,0,0,4,0,7,3,0,8,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step18206 : Forces 13 101 8 [1,5,0,0,0,4,0,7,3,0,0,2] [] Required := by
  refine splitGap ?_ step40353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40354⟩, step40355⟩, step40356⟩, True.intro⟩, step40357⟩, True.intro⟩, True.intro⟩, step40358⟩, step40359⟩, True.intro⟩
  decide +kernel

theorem step18207 : Forces 13 101 8 [1,5,0,0,0,4,0,0,3,7,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa51cc4cf34618830c2),(921,p 0xc98b50c5a4aa641cc3cd24418820c2),(132,p 0xc98b50c5a4aa239cc3cd24318818c2),(263,p 0xc98b50c5a499e39cc3cb1c318818c2)] ?_
  decide +kernel

end Pure13L101
